-- Prove2me | solution 1 for GroundTheory.Automorphic.Reduction.lintegral_chamber_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:07:22.49847+00:00
-- url     : https://prove2.me/submissions/40e2f773-226c-4639-a9fb-191a8ba6d557

import Mathlib
import Definitions.hex_d5.hex_74.Def_GroundTheory_AutomorphicForms_RealIwasawaSubgroups
import Definitions.hex_cf.hex_07.Def_GroundTheory_AutomorphicForms_ReductionLocalVolumeTorus
import Theorems.hex_1c.hex_5d.Thm_GroundTheory_Automorphic_Reduction_pair_sub_ge
import Theorems.hex_30.hex_df.Thm_GroundTheory_Automorphic_Reduction_sub_add_le_sum_pairs
import Theorems.hex_04.hex_0b.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_last
import Theorems.hex_3c.hex_59.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_castSucc
import Theorems.hex_7a.hex_b5.Thm_GroundTheory_Automorphic_Reduction_det_chamberCoords_ne_zero
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one


attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_last
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_castSucc

set_option autoImplicit false
open MeasureTheory Set Finset Real
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Reduction
namespace GroundTheory.Automorphic.Reduction
theorem _root_.solution (m : ℕ) {e : ℝ} (he : 1 ≤ e) (L α β : ℝ) :
    ∫⁻ x : Fin (m + 1) → ℝ,
      {x : Fin (m + 1) → ℝ | (∀ l : Fin m, L ≤ x l.castSucc - x l.succ) ∧
        α ≤ ∑ i, x i ∧ ∑ i, x i ≤ β}.indicator
        (fun x => ENNReal.ofReal (exp (-(e * ∑ p : StrictUpperIndex (Fin (m + 1)),
          (x p.1.1 - x p.1.2))))) x < ⊤ := by
  classical
  set K : ℝ := (Fintype.card (StrictUpperIndex (Fin (m + 1))) : ℝ) * (((m : ℝ) + 1) * min L 0)
    with hK
  set mm : ℝ := max (m : ℝ) 1 with hmm
  have hmm1 : 1 ≤ mm := le_max_right _ _

  set g : Fin (m + 1) → ℝ → ℝ := fun i => Fin.lastCases ((Icc α β).indicator (fun _ => (1 : ℝ)))
    (fun _ => (Ici L).indicator (fun y => exp (-(e / mm) * y))) i with hg
  have hgint : ∀ i, Integrable (g i) volume := by
    intro i
    induction i using Fin.lastCases with
    | last =>
      simp only [hg, Fin.lastCases_last]
      exact (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
    | cast l =>
      simp only [hg, Fin.lastCases_castSucc]
      refine IntegrableOn.integrable_indicator ?_ measurableSet_Ici
      have hpos : 0 < e / mm := div_pos (by linarith) (by linarith)
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact exp_neg_integrableOn_Ioi L hpos
  have hprod : Integrable (fun y : Fin (m + 1) → ℝ => ∏ i, g i (y i)) volume :=
    Integrable.fintype_prod hgint
  have hfin := hprod.lintegral_lt_top

  set C : ℝ := exp (-(e * K)) with hC
  have hbound : ∀ x : Fin (m + 1) → ℝ,
      {x : Fin (m + 1) → ℝ | (∀ l : Fin m, L ≤ x l.castSucc - x l.succ) ∧
        α ≤ ∑ i, x i ∧ ∑ i, x i ≤ β}.indicator
        (fun x => ENNReal.ofReal (exp (-(e * ∑ p : StrictUpperIndex (Fin (m + 1)),
          (x p.1.1 - x p.1.2))))) x ≤
      ENNReal.ofReal C * ENNReal.ofReal (∏ i, g i (chamberCoords m x i)) := by
    intro x
    by_cases hx : x ∈ {x : Fin (m + 1) → ℝ | (∀ l : Fin m, L ≤ x l.castSucc - x l.succ) ∧
        α ≤ ∑ i, x i ∧ ∑ i, x i ≤ β}
    · rw [indicator_of_mem hx, ← ENNReal.ofReal_mul (exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      obtain ⟨hd, hα, hβ⟩ := hx
      have hgx : ∏ i, g i (chamberCoords m x i) =
          exp (-(e / mm) * ∑ l : Fin m, (x l.castSucc - x l.succ)) := by
        rw [Fin.prod_univ_castSucc]
        simp only [hg, Fin.lastCases_castSucc, Fin.lastCases_last, chamberCoords_castSucc,
          chamberCoords_last]
        rw [indicator_of_mem (show ∑ j, x j ∈ Icc α β from ⟨hα, hβ⟩), mul_one,
          Finset.mul_sum, Real.exp_sum]
        refine Finset.prod_congr rfl fun l _ => ?_
        rw [indicator_of_mem (show x l.castSucc - x l.succ ∈ Ici L from hd l)]
      rw [hgx, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_

      set S : ℝ := ∑ p : StrictUpperIndex (Fin (m + 1)), (x p.1.1 - x p.1.2) with hS
      have hK0 : K ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (min_le_right _ _))
      have hSK : K ≤ S := by
        rw [hS, hK]
        calc (Fintype.card (StrictUpperIndex (Fin (m + 1))) : ℝ) * (((m : ℝ) + 1) * min L 0)
            = ∑ _p : StrictUpperIndex (Fin (m + 1)), (((m : ℝ) + 1) * min L 0) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum fun p _ => pair_sub_ge hd p.2
      have havg : (∑ l : Fin m, (x l.castSucc - x l.succ)) ≤ mm * (S - K) := by
        rcases Nat.eq_zero_or_pos m with hm0 | hm0
        · subst hm0
          simp only [Finset.univ_eq_empty, Finset.sum_empty]
          exact mul_nonneg (by linarith) (by linarith)
        · calc (∑ l : Fin m, (x l.castSucc - x l.succ)) ≤ ∑ _l : Fin m, (S - K) :=
                Finset.sum_le_sum fun l _ => by linarith [sub_add_le_sum_pairs hd l]
            _ = (m : ℝ) * (S - K) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
            _ ≤ mm * (S - K) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
      have hmmpos : 0 < mm := by linarith
      have h1 : (e / mm) * (∑ l : Fin m, (x l.castSucc - x l.succ)) ≤ e * (S - K) := by
        calc (e / mm) * (∑ l : Fin m, (x l.castSucc - x l.succ)) ≤ (e / mm) * (mm * (S - K)) :=
              mul_le_mul_of_nonneg_left havg (div_nonneg (by linarith) hmmpos.le)
          _ = e * (S - K) := by field_simp
      nlinarith
    · rw [indicator_of_notMem hx]
      exact zero_le

  have hT := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure (Fin (m + 1) → ℝ)))
    (det_chamberCoords_ne_zero m)
  have hgm : ∀ i, Measurable (g i) := by
    intro i
    induction i using Fin.lastCases with
    | last => simp only [hg, Fin.lastCases_last]; exact measurable_const.indicator measurableSet_Icc
    | cast l =>
      simp only [hg, Fin.lastCases_castSucc]
      exact (measurable_exp.comp (measurable_const.mul measurable_id)).indicator measurableSet_Ici
  have hmeasG : Measurable fun y : Fin (m + 1) → ℝ => ENNReal.ofReal (∏ i, g i (y i)) :=
    ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ =>
      (hgm i).comp (measurable_pi_apply (X := fun _ : Fin (m + 1) => ℝ) i))
  calc _ ≤ ∫⁻ x, ENNReal.ofReal C * ENNReal.ofReal (∏ i, g i (chamberCoords m x i)) :=
        lintegral_mono hbound
    _ = ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (∏ i, g i (chamberCoords m x i)) :=
        lintegral_const_mul _ (hmeasG.comp (LinearMap.continuous_of_finiteDimensional _).measurable)
    _ = ENNReal.ofReal C * ∫⁻ y, ENNReal.ofReal (∏ i, g i (y i))
          ∂(Measure.map (chamberCoords m) volume) := by
        rw [lintegral_map hmeasG (LinearMap.continuous_of_finiteDimensional _).measurable]
    _ < ⊤ := by
        rw [hT, lintegral_smul_measure]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)
end GroundTheory.Automorphic.Reduction
