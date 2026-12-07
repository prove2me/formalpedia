-- Prove2me | solution 1 for GlobalTheory.LogFirstOrder.rhoC_ofA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:00:46.513804+00:00
-- url     : https://prove2.me/submissions/2c622766-5628-4a30-bb9a-2d20e038ea9e

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_99.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateLogNeZero
import Theorems.hex_b6.hex_a6.Thm_GlobalTheory_AcrisK_ofA_inO
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.AinfK GroundTheory.LocalField.FormalGroup GlobalTheory.AcrisK
open scoped Formalism.Per
open GlobalTheory GlobalTheory.LogFirstOrder
variable {l : ℕ} [hl : Fact l.Prime] (K : FinExt l)
variable {K}
variable (K)
namespace GlobalTheory.LogFirstOrder
theorem _root_.solution (z : AK K) : rhoC K (ofA K z) = Ideal.Quotient.mk _ z := by
  refine RingHom.congr_fun (GlobalTheory.AinfK.ringHom_ext (u := (rhoC K).comp (ofA K)) (v := Ideal.Quotient.mk _)
    (fun a => ?_) (fun c => ?_)) z
  · rw [RingHom.comp_apply, ofA_inA, rhoC, GlobalTheory.AcrisK.lift_inC, sig_aC]; rfl
  · rw [RingHom.comp_apply, ofA_inO, rhoC, GlobalTheory.AcrisK.lift_inI]; rfl
end GlobalTheory.LogFirstOrder
