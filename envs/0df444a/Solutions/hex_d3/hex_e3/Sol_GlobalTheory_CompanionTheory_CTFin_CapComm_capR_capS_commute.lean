-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CTFin.CapComm.capR_capS_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:27:52.758717+00:00
-- url     : https://prove2.me/submissions/a1d105c1-139b-4198-bd8e-fe605cb8773a

import Mathlib
import Definitions.hex_94.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapS
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CapelliDetBlockLeviCongrModUpperBlockIdeal
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_fb.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliOperatorsCommute
import Theorems.hex_bc.hex_b8.Thm_GlobalTheory_CompanionTheory_CTFin_CapComm_qdet_commute_self
import Theorems.hex_f0.hex_d6.Thm_GlobalTheory_CapHC_glRel_restrict
import Theorems.hex_0e.hex_e2.Thm_GlobalTheory_CapHC_qdet_comm
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_CuspRep_glRel_Eop
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin GlobalTheory.CompanionTheory.CTFin.CapComm
open Formalism.REAL
namespace GlobalTheory.CompanionTheory.CTFin.CapComm
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (r s : ℕ) (τ : E →+* ℂ)
    (u v : ℂ) :
    Commute (capR r s τ u) (capR r s τ v) ∧ Commute (capR r s τ u) (capS r s τ v) ∧
      Commute (capS r s τ u) (capS r s τ v) := by
  have hE := glRel_Eop (E := E) (a := r + s) τ
  refine ⟨?_, ?_, ?_⟩
  · exact qdet_commute_self (GlobalTheory.CapHC.glRel_restrict hE _ (Fin.castAdd_injective _ _)) _ _
  · exact (GlobalTheory.CapHC.qdet_comm hE _ _).symm
  · exact qdet_commute_self (GlobalTheory.CapHC.glRel_restrict hE _ (Fin.natAdd_injective _ _)) _ _
end GlobalTheory.CompanionTheory.CTFin.CapComm
