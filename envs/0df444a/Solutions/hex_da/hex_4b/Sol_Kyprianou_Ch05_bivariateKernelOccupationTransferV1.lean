-- Prove2me | solution 1 for Kyprianou.Ch05.bivariateKernelOccupationTransferV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:04:19.268493+00:00
-- url     : https://prove2.me/submissions/fde5d9c6-a4fd-4a47-87a5-a493a4c11d70

import Theorems.hex_25.hex_54.Thm_Kyprianou_Ch05_weightedOccupationLintegralGenericV1
import Theorems.hex_f2.hex_15.Thm_Kyprianou_Ch04_ito43_levy_joint_version
import Definitions.hex_de.hex_e2.Def_Kyprianou_Ch05_BivariateKilledSubordinator
import Theorems.hex_74.hex_d1.Thm_Kyprianou_Ch05_bivariateCrossingKernelMeasurableV1
import Theorems.hex_b6.hex_12.Thm_Kyprianou_Ch02_levyCoordinateAEMeasurableV1
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem solution
    {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Λ) [IsProbabilityMeasure Q]
    (X Y : NNReal → Ω → ℝ) (W : NNReal → Λ → ℝ × ℝ)
    (death : Ω → WithTop NNReal) (η dX dY : ℝ) (Pi U : Measure (ℝ × ℝ))
    [SigmaFinite Pi]
    (h : Kyprianou.Ch05.IsKilledBivariateSubordinator P X Y death η dX dY Pi)
    (hU : Kyprianou.Ch05.IsBivariateKilledPotential P X Y death U)
    (hW : ∀ t, Measurable (W t))
    (hLaw : ∀ t, P.map (fun w => (X t w,Y t w)) = Q.map (W t))
    (x : ℝ) (T S B A : Set ℝ) (hT : MeasurableSet T) (hS : MeasurableSet S)
    (hB : MeasurableSet B) (hA : MeasurableSet A) :
    Kyprianou.Ch05.bivariateQuadrupleKernel U Pi x T S B A =
      ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-η*t)) *
        (∫⁻ p : ℝ × ℝ, (∫⁻ z : ℝ × ℝ,
          if z.1 ∈ T ∧ p.1 ∈ S ∧ x-p.2 ∈ B ∧ p.2+z.2-x ∈ A ∧
            p.2 ≤ x ∧ x < p.2+z.2 then (1 : ENNReal) else 0 ∂Pi)
          ∂(Q.map (W t.toNNReal))) ∂volume := by
  classical
  let k : ℝ × ℝ → ENNReal := fun p => ∫⁻ z : ℝ × ℝ,
    if z.1 ∈ T ∧ p.1 ∈ S ∧ x-p.2 ∈ B ∧ p.2+z.2-x ∈ A ∧
      p.2 ≤ x ∧ x < p.2+z.2 then (1 : ENNReal) else 0 ∂Pi
  have hk : Measurable k := Kyprianou.Ch05.bivariateCrossingKernelMeasurableV1 Pi x T S B A hT hS hB hA
  have hxy (t : NNReal) : AEMeasurable (fun w => (X t w,Y t w)) P :=
    (Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P X h.1.1 t).prodMk
      (Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P Y h.2.1.1 t)
  have houter (g : ℝ × ℝ → ENNReal) (hg : Measurable g) :
      AEMeasurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-η*t)) *
        ∫⁻ w, g (X t.toNNReal w,Y t.toNNReal w) ∂P)
        (volume.restrict (Ici (0 : ℝ))) := by
    obtain ⟨X', hXm, hXe, _⟩ := Kyprianou.Ch04.ito43_levy_joint_version P X h.1.1
    obtain ⟨Y', hYm, hYe, _⟩ := Kyprianou.Ch04.ito43_levy_joint_version P Y h.2.1.1
    have hpair : Measurable (fun p : ℝ × Ω => (X' p.1.toNNReal p.2,Y' p.1.toNNReal p.2)) :=
      (hXm.prodMk hYm).comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
    have hm := (hg.comp hpair).lintegral_prod_right' (ν := P)
    have hc : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-η*t))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const_mul _))
    apply (hc.aemeasurable.mul hm.aemeasurable).congr
    filter_upwards with t
    change ENNReal.ofReal (Real.exp (-η*t)) * (∫⁻ w, g (X' t.toNNReal w,Y' t.toNNReal w) ∂P) = _
    congr 1
    apply lintegral_congr_ae
    filter_upwards [hXe,hYe] with w hw hv
    rw [hw t.toNNReal,hv t.toNNReal]
  have hset (C : Set (ℝ × ℝ)) (hC : MeasurableSet C) :
      U C = ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-η*t)) *
        P {w : Ω | (X t.toNNReal w,Y t.toNNReal w) ∈ C} ∂volume := by
    rcases h with ⟨_,_,_,_,_,_,_,hSurv,hIndep,_,_,_⟩
    rw [hU C hC]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have hi : IndepFun death (fun w s => (X s w,Y s w)) P := hIndep
    have hj := hi.comp measurable_id (measurable_pi_apply t.toNNReal)
    have he := hj.measure_inter_preimage_eq_mul (Ioi (t.toNNReal : WithTop NNReal)) C
      measurableSet_Ioi hC
    have hs := hSurv t.toNNReal
    rw [Real.coe_toNNReal t ht] at hs
    change P {w : Ω | (t.toNNReal : WithTop NNReal) < death w ∧
        (X t.toNNReal w,Y t.toNNReal w) ∈ C} = _ at he
    refine he.trans ?_
    change P {w : Ω | (t.toNNReal : WithTop NNReal) < death w} *
      P {w : Ω | (X t.toNNReal w,Y t.toNNReal w) ∈ C} = _
    rw [hs]
  change (∫⁻ p, k p ∂U) = ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-η*t)) *
    (∫⁻ p, k p ∂(Q.map (W t.toNNReal))) ∂volume
  rw [Kyprianou.Ch05.weightedOccupationLintegralGenericV1 P U
    (fun t w => (X t.toNNReal w,Y t.toNNReal w))
    (fun t => ENNReal.ofReal (Real.exp (-η*t))) (fun t => hxy t.toNNReal)
    houter hset k hk]
  apply lintegral_congr
  intro t
  rw [← lintegral_map' hk.aemeasurable (hxy t.toNNReal),hLaw]
