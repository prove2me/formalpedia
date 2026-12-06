-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.killedPutCandidateLIntegral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T22:19:48.090922+00:00
-- url     : https://prove2.me/submissions/a72908cb-9ace-4452-b292-21c9cff3b666

import Theorems.hex_6d.hex_8a.Thm_Kyprianou_Ch09_McKean_aeIndependentProductMap
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

/-- The normalized McKean candidate can be evaluated as a nonnegative
integral of the bounded hinge against a fresh sampled path and horizon
with its genuine mapped law. -/
theorem solution {Ω E Y R : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace Y] [MeasurableSpace R] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (X : Ω → Y) (hX : Measurable X) (e : E → R) (he : AEMeasurable e ν)
    (J : Y × R → ℝ) (hJ : Measurable J)
    (I : Ω × E → ℝ) (hI : AEMeasurable I (P.prod ν))
    (hEq : (fun p : Ω × E => J (X p.1,e p.2)) =ᵐ[P.prod ν] I)
    (K m : ℝ) (hK : 0 < K) (hm : 0 < m) (x : ℝ) :
    ENNReal.ofReal ((∫ p, max (K*m - Real.exp (x + I p)) 0 ∂(P.prod ν)) / m) =
    ∫⁻ p : Ω × R, ENNReal.ofReal (max (K*m - Real.exp (x + J (X p.1,p.2))) 0 / m)
      ∂(P.prod (ν.map e)) := by
  let f := fun y : ℝ => max (K*m - Real.exp (x + y)) 0 / m
  have hfm : Measurable f :=
    ((measurable_const.sub (Real.measurable_exp.comp (measurable_const.add measurable_id))).max
      measurable_const).div measurable_const
  have hfb (y : ℝ) : 0 ≤ f y ∧ f y ≤ K := by
    refine ⟨div_nonneg (le_max_right _ _) hm.le,?_⟩
    apply (div_le_iff₀ hm).mpr
    exact max_le (sub_le_self _ (Real.exp_nonneg _)) (mul_nonneg hK.le hm.le)
  have hInt : Integrable (fun p => f (I p)) (P.prod ν) := by
    apply (integrable_const K).mono' (hfm.comp_aemeasurable hI).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun p => by
      change ‖f (I p)‖ ≤ K
      rw [Real.norm_eq_abs, abs_of_nonneg (hfb _).1]
      exact (hfb _).2
  have hMap : (P.prod ν).map (fun p : Ω × E => (p.1,e p.2)) = P.prod (ν.map e) := by
    simpa only [id_eq, Measure.map_id] using Kyprianou.Ch09.McKean.aeIndependentProductMap
      P ν id e measurable_id.aemeasurable he
  have hMeas : Measurable (fun p : Ω × R => ENNReal.ofReal (f (J (X p.1,p.2)))) :=
    hfm.ennreal_ofReal.comp (hJ.comp (hX.prodMap measurable_id))
  change ENNReal.ofReal ((∫ p, max (K*m - Real.exp (x + I p)) 0 ∂(P.prod ν)) / m) =
    ∫⁻ p, ENNReal.ofReal (f (J (X p.1,p.2))) ∂(P.prod (ν.map e))
  rw [← integral_div]
  change ENNReal.ofReal (∫ p, f (I p) ∂(P.prod ν)) = _
  rw [ofReal_integral_eq_lintegral_ofReal hInt (Filter.Eventually.of_forall fun _ => (hfb _).1),
    ← hMap, lintegral_map' hMeas.aemeasurable
      (measurable_fst.aemeasurable.prodMk he.comp_snd)]
  apply lintegral_congr_ae
  exact hEq.symm.fun_comp (fun y => ENNReal.ofReal (f y))
