-- Prove2me | solution 1 for TwoSidedPI.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T20:21:21.1837+00:00
-- url     : https://prove2.me/submissions/cce3c3d0-769b-444e-9c79-f464925cf599

import Mathlib
import Definitions.hex_66.hex_71.Def_TwoSidedPI_OptB
import Definitions.hex_52.hex_98.Def_TwoSidedPI_Prices
import Theorems.hex_bf.hex_b5.Thm_TwoSidedPI_lemma_6_ineq_1
import Theorems.hex_aa.hex_0c.Thm_TwoSidedPI_lemma_6_ineq_2

open MeasureTheory TwoSidedPI

namespace TwoSidedPI_Lemma6

lemma optB_integrable {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) [∀ a, IsProbabilityMeasure (D a)]
    (hDi : ∀ a, Integrable id (D a)) (Y : Finset B) (r : ℕ) :
    Integrable (fun v : B ⊕ S → ℝ => optB M (fun k => v (Sum.inl k)) Y r) (Measure.pi D) := by
  have hcoord : ∀ a : B ⊕ S, Integrable (fun v : B ⊕ S → ℝ => v a) (Measure.pi D) := by
    intro a
    have hmp : MeasurePreserving (Function.eval a) (Measure.pi D) (D a) :=
      measurePreserving_eval D a
    exact hmp.integrable_comp_of_integrable (hDi a)
  unfold optB
  classical
  set F := Finset.univ.filter
    (fun B' : Finset B => Disjoint B' Y ∧ M.Indep ↑(B' ∪ Y) ∧ (B' ∪ Y).card ≤ r)
  by_cases hF : F.Nonempty
  · simp only [dif_pos hF]
    have hsum_int : ∀ B' : Finset B,
        Integrable (fun v : B ⊕ S → ℝ => ∑ k ∈ B', v (Sum.inl k)) (Measure.pi D) := fun B' =>
      integrable_finsetSum B' (fun k _ => hcoord (Sum.inl k))
    have hmeas : AEStronglyMeasurable
        (fun v : B ⊕ S → ℝ => F.sup' hF (fun B' => ∑ k ∈ B', v (Sum.inl k))) (Measure.pi D) := by
      have hm : ∀ (T : Finset (Finset B)) (hT : T.Nonempty),
          AEStronglyMeasurable
            (fun v : B ⊕ S → ℝ => T.sup' hT (fun B' => ∑ k ∈ B', v (Sum.inl k))) (Measure.pi D) := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro hT; exact absurd hT Finset.not_nonempty_empty
        | @insert B' T' hBT' ih =>
          intro hT
          by_cases hT' : T'.Nonempty
          · have heq : (fun v : B ⊕ S → ℝ =>
                (insert B' T').sup' hT (fun C => ∑ k ∈ C, v (Sum.inl k))) =
                (fun v => (∑ k ∈ B', v (Sum.inl k)) ⊔
                  T'.sup' hT' (fun C => ∑ k ∈ C, v (Sum.inl k))) := by
              funext v; exact Finset.sup'_insert hT' _
            rw [heq]
            exact (hsum_int B').aestronglyMeasurable.sup (ih hT')
          · have hT0 : T' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT'
            subst hT0
            simpa using (hsum_int B').aestronglyMeasurable
      exact hm F hF
    have hbound_int : Integrable (fun v : B ⊕ S → ℝ => ∑ k : B, ‖v (Sum.inl k)‖) (Measure.pi D) :=
      integrable_finsetSum Finset.univ (fun k _ => (hcoord (Sum.inl k)).norm)
    refine hbound_int.mono' hmeas (Filter.Eventually.of_forall (fun v => ?_))
    rw [Real.norm_eq_abs, abs_le]
    have ⟨B0, hB0⟩ := hF
    constructor
    · have hle : ∑ k ∈ B0, v (Sum.inl k) ≤ F.sup' hF (fun B' => ∑ k ∈ B', v (Sum.inl k)) :=
        Finset.le_sup' (fun B' => ∑ k ∈ B', v (Sum.inl k)) hB0
      have h1 : -(∑ k : B, ‖v (Sum.inl k)‖) ≤ ∑ k ∈ B0, v (Sum.inl k) := by
        have h2 : |∑ k ∈ B0, v (Sum.inl k)| ≤ ∑ k : B, |v (Sum.inl k)| := by
          calc |∑ k ∈ B0, v (Sum.inl k)|
              ≤ ∑ k ∈ B0, |v (Sum.inl k)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k : B, |v (Sum.inl k)| :=
                Finset.sum_le_univ_sum_of_nonneg (fun k => abs_nonneg _)
        simp only [Real.norm_eq_abs]
        linarith [(abs_le.mp h2).1]
      linarith
    · refine Finset.sup'_le hF _ (fun B' _ => ?_)
      calc ∑ k ∈ B', v (Sum.inl k)
          ≤ ∑ k ∈ B', |v (Sum.inl k)| := Finset.sum_le_sum (fun k _ => le_abs_self _)
        _ ≤ ∑ k : B, |v (Sum.inl k)| := Finset.sum_le_univ_sum_of_nonneg (fun k => abs_nonneg _)
        _ = ∑ k : B, ‖v (Sum.inl k)‖ := by simp [Real.norm_eq_abs]
  · simp only [dif_neg hF]
    exact integrable_const 0

lemma ae_nonneg_pi {B S : Type*} [Fintype B] [Fintype S]
    (D : B ⊕ S → Measure ℝ) [∀ a, IsProbabilityMeasure (D a)]
    (hD0 : ∀ a, D a (Set.Iio 0) = 0) :
    ∀ᵐ v ∂(Measure.pi D), ∀ k : B, 0 ≤ v (Sum.inl k) := by
  have hae : ∀ k : B, ∀ᵐ v ∂(Measure.pi D), 0 ≤ v (Sum.inl k) := by
    intro k
    have hmp : MeasurePreserving (Function.eval (Sum.inl k : B ⊕ S)) (Measure.pi D) (D (Sum.inl k)) :=
      measurePreserving_eval D (Sum.inl k)
    have h1 : ∀ᵐ x ∂(D (Sum.inl k)), 0 ≤ x := by
      rw [ae_iff]
      convert hD0 (Sum.inl k) using 2
      ext x; simp
    exact hmp.quasiMeasurePreserving.ae h1
  exact ae_all_iff.mpr hae

end TwoSidedPI_Lemma6

open TwoSidedPI_Lemma6

theorem solution {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (hE : M.E = Set.univ)
    (D : B ⊕ S → Measure ℝ) [∀ a, IsProbabilityMeasure (D a)]
    (hD0 : ∀ a, D a (Set.Iio 0) = 0) (hDi : ∀ a, Integrable id (D a))
    (i : B) (j : S) (X X' : Finset B) (r r' : ℕ) (hXX' : X ⊆ X') (hr : r' ≤ r) (hi : i ∉ X') :
    price M D X r i j ≤ price M D X' r' i j := by
  unfold price
  classical
  by_cases hcan' : CanAdd M X' r' i
  · have hcan : CanAdd M X r i := by
      refine ⟨hcan'.1.subset (Finset.coe_subset.mpr (Finset.insert_subset_insert i hXX')), ?_⟩
      exact le_trans (Finset.card_le_card (Finset.insert_subset_insert i hXX')) (le_trans hcan'.2 hr)
    rw [if_pos hcan, if_pos hcan']
    rw [WithTop.coe_le_coe]
    unfold priceReal
    gcongr
    unfold thrBReal
    have hint1 := (optB_integrable M D hDi X r).sub (optB_integrable M D hDi (insert i X) r)
    have hint2 := (optB_integrable M D hDi X' r').sub (optB_integrable M D hDi (insert i X') r')
    refine integral_mono_ae hint1 hint2 ?_
    filter_upwards [ae_nonneg_pi D hD0] with v hv
    have h1 := lemma_6_ineq_1 M hE (fun k => v (Sum.inl k)) hv i X r r' hr hcan.1
      (le_trans (Finset.card_le_card (Finset.insert_subset_insert i hXX')) hcan'.2)
    have h2 := lemma_6_ineq_2 M hE (fun k => v (Sum.inl k)) hv i X X' r' hXX' hi hcan'.1 hcan'.2
    exact le_trans h1 h2
  · rw [if_neg hcan']
    exact le_top
