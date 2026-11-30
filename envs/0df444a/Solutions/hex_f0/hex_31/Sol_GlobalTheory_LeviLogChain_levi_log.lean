-- Prove2me | solution 1 for GlobalTheory.LeviLogChain.levi_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:23:20.956647+00:00
-- url     : https://prove2.me/submissions/baf693dc-1ce2-4dfa-a131-c53d19f7e48b

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_d1.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormLogPotentialFormula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.LeviLogChain
variable {e : ℕ}
namespace GlobalTheory.LeviLogChain
theorem _root_.solution {r : (Fin e → ℂ) → ℝ} {z : Fin e → ℂ} (hr : ContDiffAt ℝ 2 r z) (hz : 0 < r z)
    (w : Fin e → ℂ) :
    levi (fun x => Real.log (r x)) z w = levi r z w / r z -
      ((fderiv ℝ r z w ^ 2 + fderiv ℝ r z (Complex.I • w) ^ 2) / 4) / r z ^ 2 := by
  have hz0 : r z ≠ 0 := hz.ne'
  have hr' : HasFDerivAt (fderiv ℝ r) (fderiv ℝ (fderiv ℝ r) z) z :=
    ((hr.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hinv : HasFDerivAt (fun x => (r x)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(r z ^ 2)⁻¹)).comp (fderiv ℝ r z)) z :=
    (hasFDerivAt_inv hz0).comp z ((hr.differentiableAt (by norm_num)).hasFDerivAt)
  have hev : fderiv ℝ (fun x => Real.log (r x)) =ᶠ[𝓝 z] fun x => (r x)⁻¹ • fderiv ℝ r x := by
    filter_upwards [hr.eventually (by simp), hr.continuousAt.eventually_ne hz0] with y hy hy0
    have d1 := (hy.differentiableAt (by norm_num)).hasFDerivAt
    rw [(d1.log hy0).fderiv]
  have hD := ((hinv.smul hr').congr_of_eventuallyEq hev).fderiv
  unfold levi
  rw [hD]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply]
  field_simp
  ring
end GlobalTheory.LeviLogChain
