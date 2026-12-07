-- Prove2me | solution 1 for GlobalTheory.CrisToDR.thetaD_psiA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:13:53.680191+00:00
-- url     : https://prove2.me/submissions/158a8d16-46d5-4a60-84df-3b2afdd7a9ec

import Mathlib
import Definitions.hex_e8.hex_de.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_LtChar
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_00.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateDcrisFrobeniusEigen
import Definitions.hex_56.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnramifiedWittElementEq
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Definitions.hex_85.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JMemFilPOfApprox
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_ab.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodRingEmbeddingProperties
import Theorems.hex_eb.hex_a7.Thm_GlobalTheory_CrisToDR_psiA_inA
import Theorems.hex_6f.hex_cb.Thm_GlobalTheory_CrisToDR_psiA_inO
import Theorems.hex_ef.hex_a3.Thm_GlobalTheory_AinfK_thetaK_inA
import Theorems.hex_4c.hex_29.Thm_GlobalTheory_AinfK_thetaK_inO
import Theorems.hex_17.hex_f0.Thm_GlobalTheory_MemLoc_thetaD_props
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.PMC GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.MemLoc GlobalTheory.BKReal GlobalTheory.Prism
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.CrisToDR
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CrisToDR
theorem _root_.solution (C : Core l) (K : FinExt l) (x : AK K) :
    Per.θD l (psiA C K x) = ((thetaK K x : OC l) : ℂ_[l]) :=
  GlobalTheory.AinfK.induction_on x (fun a c => by
    rw [map_mul, map_mul, map_mul, psiA_inA, psiA_inO, thetaK_inA, thetaK_inO, (thetaD_props l).2.2.2.1,
      C.o_sec.th]
    rfl)
    fun x y hx hy => by rw [map_add, map_add, map_add, hx, hy]; rfl
end GlobalTheory.CrisToDR
