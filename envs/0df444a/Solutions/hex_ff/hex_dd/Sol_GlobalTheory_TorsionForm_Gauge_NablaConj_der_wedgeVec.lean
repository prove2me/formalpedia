-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Gauge.NablaConj.der_wedgeVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:59:10.525157+00:00
-- url     : https://prove2.me/submissions/3324bbb7-3c2d-46a8-8de0-62f183f3e6b3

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
import Theorems.hex_74.hex_40.Thm_GlobalTheory_TorsionForm_Gauge_NablaConj_der_apply
import Theorems.hex_c1.hex_ec.Thm_GlobalTheory_ExtFunctor_wedgeVec_apply
import Theorems.hex_72.hex_12.Thm_GlobalTheory_ExtFunctor_wedgeVec_comm
import Theorems.hex_d6.hex_af.Thm_GlobalTheory_TorsionForm_FrameContr_contr_wedgeVec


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
variable {m : ℕ}
namespace GlobalTheory.TorsionForm.Gauge.NablaConj
theorem _root_.solution (M : Matrix (Fin m) (Fin m) ℂ) (u : Fin m → ℂ) (x : Ext m) :
    der M (wedgeVec u x) = wedgeVec (u ᵥ* M) x + wedgeVec u (der M x) := by
  have e : wedgeVec (u ᵥ* M) x = ∑ i, u i • wedgeVec (M i) x := by
    simp only [wedgeVec_apply, Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct,
      Finset.sum_smul]
    exact Finset.sum_comm
  rw [e, der_apply, der_apply, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [contr_wedgeVec, map_sub, map_smul, wedgeVec_comm (M i) u, sub_neg_eq_add]
end GlobalTheory.TorsionForm.Gauge.NablaConj
