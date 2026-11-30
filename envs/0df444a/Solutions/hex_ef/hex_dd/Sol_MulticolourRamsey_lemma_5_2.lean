-- Prove2me | solution 1 for MulticolourRamsey.lemma_5_2
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T12:12:12.414594+00:00
-- url     : https://prove2.me/submissions/8a0c225e-44d7-4250-81d0-c2f2c7019ee7

import Mathlib
open scoped BigOperators

section -- RamseyBookPrepare


namespace MulticolourRamsey.BookPreparation

open Finset

abbrev Coloring (n r : ℕ) := {S : Finset (Fin n) // S.card = 2} → Fin r

def colourFrom {n r : ℕ} (χ : Coloring n r) (hr : 0 < r) (b u : Fin n) : Fin r :=
  if h : b ≠ u then χ ⟨{b,u}, Finset.card_pair h⟩ else ⟨0, hr⟩

def neighbours {n r : ℕ} (χ : Coloring n r) (hr : 0 < r)
    (U : Finset (Fin n)) (b : Fin n) (i : Fin r) : Finset (Fin n) :=
  (U.erase b).filter (fun u => colourFrom χ hr b u = i)

def nearRegular {n r : ℕ} (χ : Coloring n r) (hr : 0 < r) (ε : ℝ)
    (U : Finset (Fin n)) : Prop :=
  ∀ (i : Fin r) (b : Fin n), b ∈ U →
    (1 / (r : ℝ) - ε) * (U.card : ℝ) - 1 ≤ ((neighbours χ hr U b i).card : ℝ)

def monochromaticBook {n r : ℕ} (χ : Coloring n r) (i : Fin r)
    (A W : Finset (Fin n)) : Prop :=
  ∀ (S : Finset (Fin n)) (hS : S.card = 2), S ⊆ A ∪ W → ¬ S ⊆ W → χ ⟨S,hS⟩ = i

private theorem large_other_colour {n r : ℕ} (χ : Coloring n r) (hr : 0 < r)
    (ε : ℝ) (hε : 0 < ε) (U : Finset (Fin n)) (b : Fin n) (hb : b ∈ U) (ℓ : Fin r)
    (hbad : ((neighbours χ hr U b ℓ).card : ℝ) < (1 / (r : ℝ) - ε) * (U.card : ℝ) - 1) :
    ∃ j : Fin r, j ≠ ℓ ∧ ((1 + ε) / (r : ℝ)) * (U.card : ℝ) ≤
      ((neighbours χ hr U b j).card : ℝ) := by
  classical
  let M : Fin r → ℝ := fun i => ((neighbours χ hr U b i).card : ℝ)
  have hcard : (U.erase b).card = ∑ i : Fin r, (neighbours χ hr U b i).card := by
    exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  have herase : ((U.erase b).card : ℝ) = (U.card : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem hb, Nat.cast_sub (Finset.card_pos.mpr ⟨b,hb⟩)]
    norm_num
  have hsum : (∑ i, M i) = (U.card : ℝ) - 1 := by
    calc
      _ = ((U.erase b).card : ℝ) := by simp only [M, ← Nat.cast_sum, ← hcard]
      _ = _ := herase
  have hp : 0 < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  by_contra! hn
  let colours := (Finset.univ : Finset (Fin r)).erase ℓ
  have hrem : (∑ i ∈ colours, M i) ≤ ((r : ℝ) - 1) * (((1 + ε) / (r : ℝ)) * (U.card : ℝ)) := by
    calc
      _ ≤ ∑ _i ∈ colours, (((1 + ε) / (r : ℝ)) * (U.card : ℝ)) :=
        Finset.sum_le_sum (fun i hi => le_of_lt (hn i (Finset.ne_of_mem_erase hi)))
      _ = _ := by
        simp [colours, Nat.cast_sub (by omega : 1 ≤ r)]
  have hsplit := Finset.sum_erase_add Finset.univ M (Finset.mem_univ ℓ)
  change (∑ i ∈ colours, M i) + M ℓ = (∑ i, M i) at hsplit
  change M ℓ < (1 / (r : ℝ) - ε) * (U.card : ℝ) - 1 at hbad
  have coeff : (1 / (r : ℝ) - ε) + ((r : ℝ) - 1) * ((1 + ε) / (r : ℝ)) =
      1 - ε / (r : ℝ) := by field_simp; ring
  have hprod := congrArg (fun x : ℝ => x * (U.card : ℝ)) coeff
  have hnonneg : 0 ≤ ε / (r : ℝ) * (U.card : ℝ) := by positivity
  linarith

private structure Collection {n r : ℕ} (χ : Coloring n r) (hr : 0 < r) (ε : ℝ)
    (U : Finset (Fin n)) where
  spine : Fin r → Finset (Fin n)
  reservoir : Finset (Fin n)
  spine_sub : ∀ i, spine i ⊆ U
  reservoir_sub : reservoir ⊆ U
  spine_disjoint : ∀ i j, i ≠ j → Disjoint (spine i) (spine j)
  reservoir_disjoint : ∀ i, Disjoint (spine i) reservoir
  mono : ∀ i, monochromaticBook χ i (spine i) reservoir
  regular : nearRegular χ hr ε reservoir
  weighted_card : ((1 + ε) / (r : ℝ)) ^ (∑ i, (spine i).card) * (U.card : ℝ) ≤
    (reservoir.card : ℝ)

private theorem grow_sum {n r : ℕ} (A : Fin r → Finset (Fin n)) (j : Fin r)
    (b : Fin n) (h : b ∉ A j) :
    (∑ i, (Function.update A j (insert b (A j)) i).card) = (∑ i, (A i).card) + 1 := by
  let A' := Function.update A j (insert b (A j))
  have he : (∑ i ∈ (Finset.univ : Finset (Fin r)).erase j, (A' i).card) =
      (∑ i ∈ (Finset.univ : Finset (Fin r)).erase j, (A i).card) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [A', Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have h1 := Finset.sum_erase_add Finset.univ (fun i => (A' i).card) (Finset.mem_univ j)
  have h2 := Finset.sum_erase_add Finset.univ (fun i => (A i).card) (Finset.mem_univ j)
  have hcard : (A' j).card = (A j).card + 1 := by
    simpa [A'] using Finset.card_insert_of_notMem h
  rw [he, hcard] at h1
  change (∑ i, (A' i).card) = _
  omega

private theorem pair_with_pivot {n : ℕ} {b : Fin n} {S : Finset (Fin n)}
    (hS : S.card = 2) (hb : b ∈ S) : ∃ u ∈ S, b ≠ u ∧ S = {b,u} := by
  obtain ⟨u,v,huv,rfl⟩ := Finset.card_eq_two.mp hS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl
  · exact ⟨v, by simp, huv, rfl⟩
  · exact ⟨u, by simp, huv.symm, Finset.pair_comm _ _⟩

private theorem collection_exists {n r : ℕ} (χ : Coloring n r) (hr : 0 < r) (ε : ℝ)
    (hε : 0 < ε) (t : ℕ) : ∀ U : Finset (Fin n), U.card = t → Nonempty (Collection χ hr ε U) := by
  classical
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro U ht
    by_cases hregular : nearRegular χ hr ε U
    · refine ⟨⟨fun _ => ∅, U, by simp, Subset.rfl, by simp, by simp,
        ?_, hregular, by simp⟩⟩
      intro i S _ hS hn
      exact False.elim (hn (by simpa using hS))
    · unfold nearRegular at hregular
      push Not at hregular
      obtain ⟨ℓ, b, hb, hbad⟩ := hregular
      obtain ⟨j, _, hlarge⟩ := large_other_colour χ hr ε hε U b hb ℓ hbad
      let V := neighbours χ hr U b j
      have hVe : V ⊆ U.erase b := Finset.filter_subset _ _
      have hVU : V ⊆ U := hVe.trans (Finset.erase_subset b U)
      have hbV : b ∉ V := fun h => Finset.notMem_erase b U (hVe h)
      have hlt : V.card < t := by
        have h := Finset.card_le_card hVe
        rw [Finset.card_erase_of_mem hb, ht] at h
        have hpos := Finset.card_pos.mpr ⟨b,hb⟩
        omega
      obtain ⟨P⟩ := ih V.card hlt V rfl
      let A := Function.update P.spine j (insert b (P.spine j))
      have hAj : A j = insert b (P.spine j) := by simp [A]
      have hAi {i : Fin r} (h : i ≠ j) : A i = P.spine i :=
        Function.update_of_ne h _ _
      have hbspine (i : Fin r) : b ∉ P.spine i := fun h => hbV (P.spine_sub i h)
      have hbW : b ∉ P.reservoir := fun h => hbV (P.reservoir_sub h)
      refine ⟨⟨A, P.reservoir, ?_, P.reservoir_sub.trans hVU, ?_, ?_, ?_, P.regular, ?_⟩⟩
      · intro i
        by_cases h : i = j
        · subst i
          rw [hAj]
          exact Finset.insert_subset hb ((P.spine_sub j).trans hVU)
        · rw [hAi h]
          exact (P.spine_sub i).trans hVU
      · intro i k hik
        by_cases hi : i = j
        · subst i
          rw [hAj, hAi (Ne.symm hik), Finset.disjoint_insert_left]
          exact ⟨hbspine k, P.spine_disjoint j k hik⟩
        · rw [hAi hi]
          by_cases hk : k = j
          · subst k
            rw [hAj, disjoint_comm, Finset.disjoint_insert_left]
            exact ⟨hbspine i, P.spine_disjoint j i hik.symm⟩
          · rw [hAi hk]
            exact P.spine_disjoint i k hik
      · intro i
        by_cases h : i = j
        · subst i
          rw [hAj, Finset.disjoint_insert_left]
          exact ⟨hbW, P.reservoir_disjoint j⟩
        · rw [hAi h]
          exact P.reservoir_disjoint i
      · intro i
        by_cases hi : i = j
        · subst i
          rw [hAj]
          intro S hS hsub hnot
          rw [Finset.insert_union] at hsub
          by_cases hbS : b ∈ S
          · obtain ⟨u, hu, hbu, rfl⟩ := pair_with_pivot hS hbS
            have huAW : u ∈ P.spine j ∪ P.reservoir :=
              Finset.mem_of_mem_insert_of_ne (hsub hu) hbu.symm
            have huV : u ∈ V := (Finset.mem_union.mp huAW).elim (fun hu => P.spine_sub j hu) (fun hu => P.reservoir_sub hu)
            have hcolour : colourFrom χ hr b u = j := (Finset.mem_filter.mp huV).2
            simpa [colourFrom, hbu] using hcolour
          · exact P.mono j S hS
              (fun u hu => Finset.mem_of_mem_insert_of_ne (hsub hu) (fun he => hbS (he ▸ hu))) hnot
        · rw [hAi hi]
          exact P.mono i
      · have hsum : (∑ i, (A i).card) = (∑ i, (P.spine i).card) + 1 :=
          grow_sum _ _ _ (hbspine j)
        rw [hsum, pow_succ, mul_assoc]
        exact (mul_le_mul_of_nonneg_left hlarge (by positivity)).trans P.weighted_card

/-- The near-regular reservoir and monochromatic spines of Lemma 5.2 for a nonempty colour set. -/
theorem nearRegularBooks (n r : ℕ) (hr : 0 < r) (ε : ℝ) (hε : 0 < ε) (χ : Coloring n r) :
    ∃ (A : Fin r → Finset (Fin n)) (W : Finset (Fin n)),
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i, Disjoint (A i) W) ∧ (∀ i, monochromaticBook χ i (A i) W) ∧
      nearRegular χ hr ε W ∧
      ((1 + ε) / (r : ℝ)) ^ (∑ i, (A i).card) * (n : ℝ) ≤ (W.card : ℝ) := by
  obtain ⟨P⟩ := collection_exists χ hr ε hε _ (Finset.univ : Finset (Fin n)) rfl
  exact ⟨P.spine, P.reservoir, P.spine_disjoint, P.reservoir_disjoint, P.mono,
    P.regular, by simpa using P.weighted_card⟩

#print axioms nearRegularBooks

end MulticolourRamsey.BookPreparation

end

section -- RamseyBookBound


namespace MulticolourRamsey

open scoped BigOperators

theorem nearRegularBooksAll (n r : ℕ) (ε : ℝ) (hε : 0 < ε)
    (χ : {S : Finset (Fin n) // S.card = 2} → Fin r) :
    ∃ (A : Fin r → Finset (Fin n)) (W : Finset (Fin n)),
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i, Disjoint (A i) W) ∧
      (∀ (i : Fin r) (S : Finset (Fin n)) (hS : S.card = 2),
        S ⊆ A i ∪ W → ¬ S ⊆ W → χ ⟨S, hS⟩ = i) ∧
      (∀ (i : Fin r) (b : Fin n), b ∈ W →
        (1 / (r : ℝ) - ε) * (W.card : ℝ) - 1 ≤
          (((W.erase b).filter (fun u =>
            (if h : b ≠ u then χ ⟨{b, u}, Finset.card_pair h⟩ else i) = i)).card : ℝ)) ∧
      ((1 + ε) / (r : ℝ)) ^ (∑ i, (A i).card) * (n : ℝ) ≤ (W.card : ℝ) := by
  by_cases hr : 0 < r
  · obtain ⟨A,W,hA,hAW,hmono,hreg,hsize⟩ :=
      BookPreparation.nearRegularBooks n r hr ε hε χ
    refine ⟨A,W,hA,hAW,hmono,?_,hsize⟩
    intro i b hb
    have heq : BookPreparation.neighbours χ hr W b i =
        (W.erase b).filter (fun u =>
          (if h : b ≠ u then χ ⟨{b, u}, Finset.card_pair h⟩ else i) = i) := by
      unfold BookPreparation.neighbours
      apply Finset.filter_congr
      intro u hu
      have hbu : b ≠ u := (Finset.ne_of_mem_erase hu).symm
      simp [BookPreparation.colourFrom, hbu]
    simpa only [heq] using hreg i b hb
  · have hz : r = 0 := by omega
    subst r
    refine ⟨fun _ => ∅, Finset.univ, ?_, ?_, ?_, ?_, by simp⟩
    all_goals intro i; exact i.elim0

#print axioms nearRegularBooksAll

end MulticolourRamsey

end

namespace MulticolourRamsey

theorem _root_.solution (n r : ℕ) (ε : ℝ) (hε : 0 < ε)
    (χ : {S : Finset (Fin n) // S.card = 2} → Fin r) :
    ∃ (A : Fin r → Finset (Fin n)) (W : Finset (Fin n)),
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i, Disjoint (A i) W) ∧
      (∀ (i : Fin r) (S : Finset (Fin n)) (hS : S.card = 2),
        S ⊆ A i ∪ W → ¬ S ⊆ W → χ ⟨S, hS⟩ = i) ∧
      (∀ (i : Fin r) (b : Fin n), b ∈ W →
        (1 / (r : ℝ) - ε) * (W.card : ℝ) - 1 ≤
          (((W.erase b).filter (fun u =>
            (if h : b ≠ u then χ ⟨{b, u}, Finset.card_pair h⟩ else i) = i)).card : ℝ)) ∧
      ((1 + ε) / (r : ℝ)) ^ (∑ i, (A i).card) * (n : ℝ) ≤ (W.card : ℝ) := MulticolourRamsey.nearRegularBooksAll n r ε hε χ

end MulticolourRamsey
