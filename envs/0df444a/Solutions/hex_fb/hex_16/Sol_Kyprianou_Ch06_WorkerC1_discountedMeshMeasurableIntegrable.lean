-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.discountedMeshMeasurableIntegrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T08:04:07.717448+00:00
-- url     : https://prove2.me/submissions/4a1708fd-0214-49bf-870b-a1589b84c18b

import Mathlib
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Theorems.hex_de.hex_79.Thm_Kyprianou_Ch06_WorkerC1_delayedMeshDiscountGeometricBound
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06
theorem solution
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega) (hF : IsFiltration F)
    (d c : NNReal) (hd : 0 < d) (T : Nat → Omega → WithTop NNReal)
    (hStop : ∀ i, IsStopTime F (T i))
    (hstep : ∀ i w, T i w + (d : WithTop NNReal) ≤ T (i+1) w) :
    let D (i : Nat) (w : Omega) : Real :=
      if T i w = ⊤ then 0 else Real.exp (-(((T i w).untopD 0 : NNReal) : Real))
    let V (w : Omega) : Real := (c : Real) * ∑' i, D i w
    let Z (t : NNReal) (w : Omega) : Real :=
      (c : Real) * ∑' i, if T i w ≤ (t : WithTop NNReal) then D i w else 0
    (∀ i, Measurable (D i)) ∧ Measurable V ∧ Integrable V P ∧ Integrable (fun w => (V w)^2) P ∧
      ∀ t, Measurable[F t] (Z t) ∧ Integrable (Z t) P := by
  let f (s : WithTop NNReal) : Real :=
    if s = ⊤ then 0 else Real.exp (-((s.untopD 0 : NNReal) : Real))
  have hf : Measurable f := Measurable.ite
    (measurableSet_eq_fun measurable_id measurable_const) measurable_const
    (Real.continuous_exp.measurable.comp (NNReal.continuous_coe.measurable.comp (WithTop.measurable_untopD 0)).neg)
  let D (i : Nat) (w : Omega) := f (T i w)
  let V (w : Omega) : Real := (c : Real)*∑' i, D i w
  let Z (t : NNReal) (w : Omega) : Real :=
    (c : Real)*∑' i, if T i w ≤ (t : WithTop NNReal) then D i w else 0
  have hTm (i : Nat) : Measurable (T i) := by
    apply measurable_of_Iic
    intro r
    cases r using WithTop.recTopCoe with
    | top => simp
    | coe r => exact hF.2 r _ (hStop i r)
  have hDm (i : Nat) : Measurable (D i) := hf.comp (hTm i)
  have hVm : Measurable V := measurable_const.mul (Measurable.tsum hDm)
  have hZm (t : NNReal) : Measurable[F t] (Z t) := by
    let U (i : Nat) (w : Omega) : WithTop NNReal :=
      if T i w ≤ (t : WithTop NNReal) then T i w else ⊤
    have hU (i : Nat) : Measurable[F t] (U i) := by
      apply measurable_of_Iic
      intro r
      cases r using WithTop.recTopCoe with
      | top => simp
      | coe r =>
        have he : U i ⁻¹' Iic (r : WithTop NNReal) =
            {w | T i w ≤ ((min t r : NNReal) : WithTop NNReal)} := by
          ext w
          simp only [U,mem_preimage,mem_Iic,mem_setOf_eq]
          split
          · rename_i h
            rw [WithTop.coe_min,le_min_iff]
            exact ⟨fun h' => ⟨h,h'⟩,fun h' => h'.2⟩
          · rename_i h
            constructor
            · exact fun h' => False.elim (WithTop.not_top_le_coe r h')
            · intro hh
              exact False.elim (h (hh.trans (WithTop.coe_le_coe.mpr (min_le_left _ _))))
        rw [he]
        exact hF.1 (min_le_left _ _) _ (hStop i (min t r))
    have he (i : Nat) :
        (fun w => if T i w ≤ (t : WithTop NNReal) then D i w else 0) = f ∘ U i := by
      funext w
      change (if T i w ≤ (t : WithTop NNReal) then f (T i w) else 0) = f (if T i w ≤ (t : WithTop NNReal) then T i w else ⊤)
      have ht : f ⊤ = 0 := by simp [f]
      by_cases h : T i w ≤ (t : WithTop NNReal)
      · simp only [if_pos h]
      · simp only [if_neg h,ht]
    letI : MeasurableSpace Omega := F t
    change Measurable (Z t)
    exact measurable_const.mul (Measurable.tsum (fun i => by rw [he]; exact hf.comp (hU i)))
  let B := (c : Real)*∑' i : Nat, (Real.exp (-(d : Real)))^i
  have hD (w : Omega) := Kyprianou.Ch06.WorkerC1.delayedMeshDiscountGeometricBound
    (fun i => T i w) d hd (fun i => hstep i w)
  have hB (w : Omega) : 0 ≤ V w ∧ V w ≤ B := by
    have hG := summable_geometric_of_lt_one (Real.exp_nonneg (-(d : Real)))
      (Real.exp_lt_one_iff.mpr (by exact_mod_cast neg_lt_zero.mpr hd))
    exact ⟨mul_nonneg c.coe_nonneg (tsum_nonneg fun i => ((hD w).1 i).1),
      mul_le_mul_of_nonneg_left ((hD w).2.1.tsum_le_tsum (fun i => ((hD w).1 i).2) hG) c.coe_nonneg⟩
  have hVi : Integrable V P := (integrable_const B).mono' hVm.aestronglyMeasurable
    (Eventually.of_forall fun w => by rw [Real.norm_eq_abs,abs_of_nonneg (hB w).1]; exact (hB w).2)
  have hVs : Integrable (fun w => (V w)^2) P :=
    (integrable_const (B^2)).mono' (hVm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hB w).1 (hB w).2 2)
  refine ⟨hDm,hVm,hVi,hVs,?_⟩
  intro t
  refine ⟨hZm t,?_⟩
  apply (integrable_const B).mono' ((hZm t).mono (hF.2 t) le_rfl).aestronglyMeasurable
  filter_upwards with w
  have hp := (hD w).2.2 t
  change ‖Z t w‖ ≤ B
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg c.coe_nonneg hp.2.1)]
  exact (mul_le_mul_of_nonneg_left hp.2.2 c.coe_nonneg).trans (hB w).2
