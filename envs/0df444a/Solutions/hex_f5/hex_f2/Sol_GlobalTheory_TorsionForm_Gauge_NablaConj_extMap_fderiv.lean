-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Gauge.NablaConj.extMap_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T22:03:31.941537+00:00
-- url     : https://prove2.me/submissions/f7ef2f4b-91b6-41b5-9a63-e1c1d6fc7301

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapComp
import Definitions.hex_50.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapMoebiusDenomUnit
import Definitions.hex_bd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapContraction
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapWedgeCompat
import Definitions.hex_5d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReframeVerticalDerivative
import Definitions.hex_b7.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivReframeHorizontalStatement
import Definitions.hex_2f.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MoebImaginaryPartTransformStatement
import Definitions.hex_c6.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaGaugeReframeCompat
import Theorems.hex_9f.hex_f1.Thm_GlobalTheory_TorsionForm_Gauge_NablaConj_genProd_fderiv
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_f9.hex_ec.Thm_GlobalTheory_TorsionForm_extMap_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge GlobalTheory.TorsionForm.Gauge.NablaConj
open GlobalTheory.ExtFunctor GlobalTheory.TorsionForm.FrameContr
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}
namespace GlobalTheory.TorsionForm.Gauge.NablaConj
theorem _root_.solution (ψ : V → Matrix (Fin m) (Fin m) ℂ) (x : V → Ext m) (b : V)
    (hψ : ∀ i k, DifferentiableAt ℝ (fun b' => ψ b' i k) b) (hx : DifferentiableAt ℝ x b)
    (v : V) (M : Matrix (Fin m) (Fin m) ℂ) (hM : mder ψ b v = ψ b * M) :
    fderiv ℝ (fun b' => extMap (ψ b') (x b')) b v =
      der M (extMap (ψ b) (x b)) + extMap (ψ b) (fderiv ℝ x b v) := by
  have hxS : ∀ S, HasFDerivAt (fun b' => x b' S)
      ((ContinuousLinearMap.proj S : Ext m →L[ℝ] ℂ).comp (fderiv ℝ x b)) b := fun S =>
    hasFDerivAt_pi'.1 hx.hasFDerivAt S
  have h := HasFDerivAt.fun_sum (u := Finset.univ) fun S _ =>
    (hxS S).smul (genProd_fderiv ψ b hψ v M hM S).1.hasFDerivAt
  simp only [extMap_apply]
  erw [h.fderiv]
  simp [ContinuousLinearMap.sum_apply, Finset.sum_add_distrib, map_sum,
    fun S => (genProd_fderiv ψ b hψ v M hM S).2]
end GlobalTheory.TorsionForm.Gauge.NablaConj
