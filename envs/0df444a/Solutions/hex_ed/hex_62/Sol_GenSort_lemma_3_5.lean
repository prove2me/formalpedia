-- Prove2me | solution 1 for GenSort.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @sakusakushiitake
-- created : 2026-12-10T12:04:18.293729+00:00
-- url     : https://prove2.me/submissions/b8f80cd4-3fdc-4a14-bd8c-4f1cc8e4acf5

import Mathlib
import Definitions.hex_d5.hex_54.Def_GenSort_badEdges
import Definitions.hex_76.hex_93.Def_GenSort_score
import Definitions.hex_ba.hex_86.Def_GenSort_IsTopSelection
import Definitions.hex_80.hex_d9.Def_GenSort_removalSet
import Definitions.hex_29.hex_19.Def_GenSort_IsTrueOrder
import Definitions.hex_64.hex_c5.Def_GenSort_sampleExp

/- Khanna, Putterman and Song, A Near-Optimal Generalized Sorting Algorithm,
§3.4, Lemma 3.5. Count the extra independent draw by inserting it at
each possible position. A strict earliest neighbour identifies that position. -/
open GenSort Finset

private lemma count_trials {A U : Type*} [Fintype U] {s t : ℕ}
    (B : Finset A) (M : (Fin s → B) → Finset A)
    (sub : ∀ y, M y ⊆ B)
    (adj : U → A → Prop) (rank : A → ℕ)
    (witness : ∀ y, ∀ e ∈ M y, ∃ Q : Finset U, Q.card = t ∧
      ∀ u ∈ Q, adj u e ∧ ∀ j, adj u (y j) → rank e < rank (y j)) :
    (∑ y, (M y).card) * t * (s+1) ≤ B.card ^ (s+1) * Fintype.card U := by
  classical
  choose Q hQ hw using witness
  let pick (y : Fin s → B) (e : M y) : Fin t ≃ ↥(Q y e e.property) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hQ])).symm
  let pack (y : Fin s → B) (e : M y) (i : Fin (s+1)) : Fin (s+1) → B :=
    Fin.insertNth (α := fun _ => ↥B) i ⟨e.val, sub y e.property⟩ y
  let D := (Σ y : Fin s → B, ↥(M y)) × Fin t × Fin (s+1)
  let f : D → (Fin (s+1) → B) × U := fun ⟨⟨y,e⟩,k,i⟩ =>
    (pack y e i, (pick y e k).val)
  have earliest (y : Fin s → B) (e : M y) (k : Fin t) (i : Fin (s+1)) :
      adj (pick y e k).val (pack y e i i) ∧
      ∀ j, j ≠ i → adj (pick y e k).val (pack y e i j) →
        rank (pack y e i i) < rank (pack y e i j) := by
    have h := hw y e.val e.property _ (pick y e k).property
    constructor
    · simpa only [pack, Fin.insertNth_apply_same] using h.1
    · intro j hj
      obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq hj
      simpa only [pack, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using h.2 a
  have inj : Function.Injective f := by
    rintro ⟨⟨y,e⟩,k,i⟩ ⟨⟨z,g⟩,l,j⟩ h
    have eq : pack y e i = pack z g j := congrArg Prod.fst h
    have eu : (pick y e k).val = (pick z g l).val := congrArg Prod.snd h
    have a := earliest y e k i
    have b := earliest z g l j
    rw [eq, eu] at a
    have ij : i = j := by
      by_contra ne
      exact lt_asymm (a.2 j (Ne.symm ne) b.1) (b.2 i ne a.1)
    subst j
    have yz : y = z := by
      funext m
      simpa only [pack, Fin.insertNth_apply_succAbove] using congrFun eq (i.succAbove m)
    subst z
    have eg : e = g := by
      apply Subtype.ext
      simpa only [pack, Fin.insertNth_apply_same] using congrArg Subtype.val (congrFun eq i)
    subst g
    have kl := (pick y e).injective (Subtype.ext eu)
    subst l
    rfl
  have h := Fintype.card_le_of_injective f inj
  simpa only [D, Fintype.card_prod, Fintype.card_sigma, Fintype.card_coe,
    Fintype.card_fin, Fintype.card_fun, Nat.mul_assoc] using h

private lemma late_score {L R : Type*} {s : ℕ} (E : Finset (L × R))
    (S : Fin s → R) (τ : Equiv.Perm (Fin s)) (u : L) (i : Fin s)
    (late : ∀ j, (u, S j) ∈ E → τ i < τ j) :
    (τ i).val + 1 < score E S τ u := by
  classical
  unfold score
  split
  · apply Nat.succ_le_iff.mp
    apply le_inf'
    intro j hj
    have h := late j (mem_filter.mp hj).2
    omega
  · omega

private lemma score_upper {L R : Type*} {s : ℕ} (E : Finset (L × R))
    (S : Fin s → R) (τ : Equiv.Perm (Fin s)) (u : L) (i : Fin s)
    (hi : (u, S i) ∈ E) : score E S τ u ≤ (τ i).val + 1 := by
  classical
  unfold score
  split
  · exact inf'_le _ (mem_filter.mpr ⟨mem_univ i, hi⟩)
  · rename_i h
    exact (h ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩).elim

theorem solution {n : ℕ} {L R : Type*} [Fintype L] [dl : DecidableEq L] [dr : DecidableEq R]
    (E : Finset (L × R)) (ℓ : L → Fin n) (r : R → Fin n) (π : Equiv.Perm (Fin n)) (s t : ℕ) (hs : 0 < s) (ht : 0 < t) (hw : 0 < (badEdges E ℓ r π).card)
    (τst : (Fin s → R) → Equiv.Perm (Fin s)) (hτ : ∀ S, IsTrueOrder r π S (τst S))
    (Q : (Fin s → R) → R → Finset L) (hQ : ∀ S, IsTopSelection E (score E S (τst S)) t (Q S)) :
    sampleExp (badEdges E ℓ r π) s (fun x =>
        ((badEdges (E \ removalSet E ℓ r π (fun i => (x i).2) (Q fun i => (x i).2)) ℓ r π).card :
          ℝ)) ≤
      (Fintype.card L : ℝ) * (badEdges E ℓ r π).card / ((s + 1) * t) := by
  classical
  have el : dl = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  have er : dr = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  subst dl
  subst dr
  let B := badEdges E ℓ r π
  let S (y : Fin s → B) := fun i => (y i).val.2
  let M (y : Fin s → B) :=
    badEdges (E \ removalSet E ℓ r π (S y) (Q (S y))) ℓ r π
  have sub : ∀ y, M y ⊆ B := by
    intro y e he
    obtain ⟨hm,lt⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨(mem_sdiff.mp hm).1, lt⟩
  let adj := fun (u : L) (e : L × R) => (u,e.2) ∈ E
  let rank := fun (e : L × R) => (π.symm (r e.2)).val
  have bound : (∑ y, (M y).card) * t * (s+1) ≤ B.card ^ (s+1) * Fintype.card L := by
    apply count_trials B M sub adj rank
    intro y e he
    obtain ⟨hm,lt⟩ := mem_filter.mp he
    obtain ⟨edge,notRemoved⟩ := mem_sdiff.mp hm
    have unmarked : ∀ j, (e.1, S y j) ∈ E → π.symm (r e.2) < π.symm (r (S y j)) := by
      intro j hj
      exact lt_of_lt_of_le lt (le_of_not_gt fun h =>
        notRemoved (mem_filter.mpr ⟨edge, .inl ⟨j, hj, h⟩⟩))
    have missed : e.1 ∉ Q (S y) e.2 := fun h =>
      notRemoved (mem_filter.mpr ⟨edge, .inr h⟩)
    have neighbor : e.1 ∈ (E.filter fun p => p.2 = e.2).image Prod.fst :=
      mem_image.mpr ⟨e, mem_filter.mpr ⟨edge, rfl⟩, rfl⟩
    obtain ⟨hsub,hcard,htop⟩ := hQ (S y) e.2
    have smaller := card_lt_card ((ssubset_iff_of_subset hsub).mpr ⟨e.1,neighbor,missed⟩)
    refine ⟨Q (S y) e.2, by omega, ?_⟩
    intro u hu
    constructor
    · obtain ⟨⟨a,b⟩,hp,eq⟩ := mem_image.mp (hsub hu)
      obtain ⟨hp,hb⟩ := mem_filter.mp hp
      change a = u at eq
      change b = e.2 at hb
      subst a
      subst b
      exact hp
    · intro j hj
      have top := htop u hu e.1 neighbor missed
      have upper := score_upper E (S y) (τst (S y)) u j hj
      change π.symm (r e.2) < π.symm (r (S y j))
      by_contra! h
      have late := late_score E (S y) (τst (S y)) e.1 j
        (fun m hm => hτ (S y) j m (lt_of_le_of_lt h (unmarked m hm)))
      exact (not_lt_of_ge (top.trans upper)) late
  change (∑ y, ((M y).card : ℝ)) / (B.card : ℝ)^s ≤
    (Fintype.card L : ℝ) * B.card / (((s : ℝ) + 1) * t)
  have pos : (0 : ℝ) < B.card := by exact_mod_cast hw
  rw [div_le_div_iff₀ (by positivity) (by positivity), ← Nat.cast_sum]
  have realBound : (↑(∑ y, (M y).card) : ℝ) * t * ((s : ℝ)+1) ≤
      (B.card : ℝ) ^ (s+1) * Fintype.card L := by exact_mod_cast bound
  rw [pow_succ] at realBound
  linarith only [realBound]
