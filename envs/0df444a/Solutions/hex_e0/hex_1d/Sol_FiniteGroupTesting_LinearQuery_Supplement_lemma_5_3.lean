-- Prove2me | solution 1 for FiniteGroupTesting.LinearQuery.Supplement.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T04:21:56.827125+00:00
-- url     : https://prove2.me/submissions/6fdefa14-69ef-4f6a-b90c-ecc60e187262

import Definitions.hex_c7.hex_6d.Def_FiniteGroupTesting_LinearQuery_Supplement_PartialMaps

set_option autoImplicit false

open Finset
open FiniteGroupTesting.LinearQuery FiniteGroupTesting.LinearQuery.Supplement
open scoped BigOperators

/-- Count the integers between each pair of bounds by summing first over the level. -/
private theorem sum_level_counts {α : Type*} [Fintype α] (n : ℕ) (lo hi : α → ℕ)
    (hhi : ∀ x, hi x ≤ n) :
    (∑ t ∈ range n, (univ.filter fun x => lo x ≤ t ∧ t < hi x).card) =
      ∑ x, (hi x - lo x) := by
  classical
  simp only [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  have hinterval : ((range n).filter fun t => lo x ≤ t ∧ t < hi x) = Ico (lo x) (hi x) := by
    ext t
    simp only [mem_filter, mem_range, mem_Ico]
    exact ⟨And.right, fun ht => ⟨lt_of_lt_of_le ht.2 (hhi x), ht⟩⟩
  rw [← sum_filter, hinterval]
  simp

private theorem sum_some_fibers {α β : Type*} [Fintype β] [DecidableEq β]
    (s : Finset α) (f : α → Option β) :
    (∑ y, (s.filter fun x => f x = some y).card) = (s.filter fun x => f x ≠ none).card := by
  classical
  let someEmbedding : β ↪ Option β := ⟨some, fun _ _ h => Option.some.inj h⟩
  have h := sum_card_fiberwise_eq_card_filter s (univ.map someEmbedding) f
  rw [sum_map] at h
  refine h.trans (congrArg Finset.card ?_)
  ext x
  have hsome (y : β) : someEmbedding y = some y := rfl
  cases hf : f x <;> simp [hf, hsome]

/-- Reverse the signed edge across a cut to bound the boundary of the complement. -/
private theorem card_boundary_compl_le {H : Type*} [Fintype H] [Group H] [DecidableEq H]
    {k : ℕ} (a : Fin k → H) (S : Finset H) :
    (boundary a Sᶜ).card ≤ (boundary a S).card := by
  let rev : H × Signed k → H × Signed k :=
    fun hj => (hj.1 * signedMark a hj.2, reverseSign hj.2)
  have hstep (hj : H × Signed k) : (rev hj).1 * signedMark a (rev hj).2 = hj.1 := by
    rcases hj with ⟨h, i, b⟩
    cases b <;> simp [rev, signedMark, reverseSign, mul_assoc]
  have hinv : Function.Involutive rev := by
    intro hj
    apply Prod.ext (hstep hj)
    rcases hj with ⟨h, i, b⟩
    cases b <;> rfl
  refine card_le_card_of_injOn rev ?_ hinv.injective.injOn
  intro hj hmem
  change hj ∈ boundary a Sᶜ at hmem
  change rev hj ∈ boundary a S
  have hcross : hj.1 ∉ S ∧ hj.1 * signedMark a hj.2 ∈ S := by
    simpa [boundary] using hmem
  simp only [boundary, mem_filter, mem_univ, true_and, hstep]
  exact ⟨hcross.2, hcross.1⟩

theorem solution {G H : Type} [Fintype G] [Fintype H] [Nonempty G]
    [Group H] (hcard : Fintype.card G = Fintype.card H) {k : ℕ} (hk : 0 < k)
    (op : G → G → G) (u : Signed k → G) (a : Fin k → H) (ψ : PartialMap G H)
    (Φ : ℝ) (hΦ : 0 < Φ) (hexp : ConductanceAtLeast a Φ) :
    defect ψ ≤ ((1 + Φ) / Φ) * etaAct op u a ψ := by
  classical
  let n := Fintype.card G
  let d := Fintype.card (Signed k)
  let fiber (h : H) : Finset G := univ.filter fun x => ψ x = some h
  let m (h : H) := (fiber h).card
  let S (t : ℕ) : Finset H := univ.filter fun h => t < m h
  let badAt (j : Signed k) : Finset G := univ.filter fun x => ¬actionGood op u a ψ x j
  let bad : Finset (G × Signed k) :=
    @Finset.filter _ (fun xj => ¬actionGood op u a ψ xj.1 xj.2)
      (fun _ => Classical.propDecidable _) univ
  let missing : Finset G := univ.filter fun x => ψ x = none
  let failures (hj : H × Signed k) := ((fiber hj.1).filter fun x =>
    ¬actionGood op u a ψ x hj.2).card
  have hn : 0 < n := Fintype.card_pos
  have hd : (d : ℝ) = 2 * (k : ℝ) := by
    simp [d, Fintype.card_prod, mul_comm]
  have hdpos : 0 < (d : ℝ) := by rw [hd]; positivity
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hS0 : S 0 = imageSet ψ := by
    ext h
    simp [S, m, fiber, imageSet, card_pos, Finset.Nonempty]
  have hm (h : H) : m h ≤ n := card_le_univ _
  have hlocal (hj : H × Signed k) :
      m hj.1 - m (hj.1 * signedMark a hj.2) ≤ failures hj := by
    let good := (fiber hj.1).filter fun x => actionGood op u a ψ x hj.2
    have hgood {x : G} (hx : x ∈ good) :
        ψ (op x (u hj.2)) = some (hj.1 * signedMark a hj.2) ∧
          op (op x (u hj.2)) (u (reverseSign hj.2)) = x := by
      have hx' := mem_filter.mp hx
      have hxvalue := (mem_filter.mp hx'.1).2
      obtain ⟨h, hvalue, hnext, hback⟩ := hx'.2
      have he : h = hj.1 := Option.some.inj (hvalue.symm.trans hxvalue)
      subst h
      exact And.intro hnext hback
    have hinj : good.card ≤ m (hj.1 * signedMark a hj.2) := by
      refine card_le_card_of_injOn (fun x => op x (u hj.2)) ?_ ?_
      · intro x hx
        exact mem_filter.mpr ⟨mem_univ _, (hgood hx).1⟩
      · intro x hx y hy hxy
        exact (hgood hx).2.symm.trans ((congrArg (fun z => op z (u (reverseSign hj.2))) hxy).trans
          (hgood hy).2)
    have hcount : good.card + failures hj = m hj.1 :=
      card_filter_add_card_filter_not (s := fiber hj.1) (fun x => actionGood op u a ψ x hj.2)
    omega
  have htotal : (∑ hj, failures hj) ≤ bad.card := by
    rw [Fintype.sum_prod_type_right]
    calc
      _ ≤ ∑ j, (badAt j).card := by
        apply sum_le_sum
        intro j _
        have h := sum_some_fibers (badAt j) ψ
        calc
          (∑ h, failures (h, j)) = ∑ h, ((badAt j).filter fun x => ψ x = some h).card := by
            apply sum_congr rfl
            intro h _
            simp [failures, fiber, badAt, filter_filter, and_comm]
          _ ≤ (badAt j).card := h.le.trans (card_filter_le _ _)
      _ = bad.card := by
        simp only [bad, badAt, card_eq_sum_ones, sum_filter, Fintype.sum_prod_type_right]
        apply sum_congr rfl
        intro sign _
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro x _
        by_cases hx : actionGood op u a ψ x (i, sign) <;> simp [hx]
  have hboundaries : (∑ t ∈ range n, (boundary a (S t)).card) ≤ bad.card := by
    calc
      _ = ∑ hj : H × Signed k, (m hj.1 - m (hj.1 * signedMark a hj.2)) := by
        simpa [boundary, S, not_lt, and_comm] using
          (sum_level_counts n (fun hj : H × Signed k => m (hj.1 * signedMark a hj.2))
            (fun hj => m hj.1) (fun hj => hm hj.1))
      _ ≤ ∑ hj, failures hj := sum_le_sum fun hj _ => hlocal hj
      _ ≤ bad.card := htotal
  have hlevels : (∑ t ∈ range n, (S t).card) + missing.card = n := by
    have hpartition := card_filter_add_card_filter_not (s := (univ : Finset G)) (fun x => ψ x = none)
    have hsum : (∑ t ∈ range n, (S t).card) = ∑ h, m h := by
      simpa [S] using (sum_level_counts n (fun _ => 0) m hm)
    rw [hsum, sum_some_fibers univ ψ]
    simpa [missing, n, add_comm] using hpartition
  have hmissing : missing.card * d ≤ bad.card := by
    have hsubset : missing ×ˢ (univ : Finset (Signed k)) ⊆ bad := by
      intro xj hxj
      have hnone : ψ xj.1 = none := (mem_filter.mp (mem_product.mp hxj).1).2
      simp only [bad, mem_filter, mem_univ, true_and]
      rintro ⟨h, hh, _, _⟩
      rw [hnone] at hh
      contradiction
    simpa [d] using card_le_card hsubset
  have hsmall (T : Finset H) (hT : 2 * T.card ≤ Fintype.card H) :
      Φ * (d : ℝ) * T.card ≤ (boundary a T).card := by
    rw [hd]
    by_cases hpos : 0 < T.card
    · exact hexp T hpos hT
    · have hzero : T.card = 0 := by omega
      simp [hzero]
  have hzero_boundary : ((boundary a (S 0)).card : ℝ) ≤ bad.card := by
    have hmem : 0 ∈ range n := mem_range.mpr hn
    exact_mod_cast (single_le_sum (f := fun t => (boundary a (S t)).card)
      (fun _ _ => Nat.zero_le _) hmem).trans hboundaries
  have hraw : Φ * (d : ℝ) * ((n : ℝ) - (S 0).card) ≤ (1 + Φ) * bad.card := by
    by_cases hhalf : 2 * (S 0).card ≤ Fintype.card H
    · have ht (t : ℕ) : 2 * (S t).card ≤ Fintype.card H := by
        apply le_trans _ hhalf
        have hsub : S t ⊆ S 0 := by
          intro h hh
          exact mem_filter.mpr ⟨mem_univ _, Nat.zero_lt_of_lt (mem_filter.mp hh).2⟩
        exact Nat.mul_le_mul_left 2 (card_le_card hsub)
      have hsum : Φ * (d : ℝ) * (∑ t ∈ range n, ((S t).card : ℝ)) ≤ bad.card := by
        rw [mul_sum]
        refine (sum_le_sum fun t _ => hsmall (S t) (ht t)).trans ?_
        exact_mod_cast hboundaries
      have hlevels' : (∑ t ∈ range n, ((S t).card : ℝ)) + missing.card = n := by
        exact_mod_cast hlevels
      have hmissing' : (missing.card : ℝ) * d ≤ bad.card := by exact_mod_cast hmissing
      have hall : Φ * (d : ℝ) * n ≤ (1 + Φ) * bad.card := by
        rw [← hlevels', mul_add]
        have h := mul_le_mul_of_nonneg_left hmissing' hΦ.le
        linarith only [hsum, h]
      exact (mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg _))
        (mul_nonneg hΦ.le hdpos.le)).trans hall
    · have hhalf' : 2 * ((S 0)ᶜ).card ≤ Fintype.card H := by
        have h := card_add_card_compl (S 0)
        omega
      have hcomp : (((S 0)ᶜ).card : ℝ) = (n : ℝ) - (S 0).card := by
        have h : ((S 0).card : ℝ) + ((S 0)ᶜ).card = n := by
          exact_mod_cast (card_add_card_compl (S 0)).trans hcard.symm
        linarith
      rw [← hcomp]
      calc
        _ ≤ ((boundary a (S 0)ᶜ).card : ℝ) := hsmall _ hhalf'
        _ ≤ ((boundary a (S 0)).card : ℝ) := by exact_mod_cast card_boundary_compl_le a (S 0)
        _ ≤ (bad.card : ℝ) := hzero_boundary
        _ ≤ (1 + Φ) * bad.card := le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith)
  rw [defect, etaAct, uniformProbability, Fintype.card_prod, Nat.cast_mul, ← hS0]
  change 1 - ((S 0).card : ℝ) / n ≤ ((1 + Φ) / Φ) * ((bad.card : ℝ) / (n * d))
  calc
    _ = (Φ * (d : ℝ) * ((n : ℝ) - (S 0).card)) / (Φ * (n * d)) := by
      field_simp
    _ ≤ ((1 + Φ) * bad.card) / (Φ * (n * d)) :=
      div_le_div_of_nonneg_right hraw (by positivity)
    _ = _ := by ring
