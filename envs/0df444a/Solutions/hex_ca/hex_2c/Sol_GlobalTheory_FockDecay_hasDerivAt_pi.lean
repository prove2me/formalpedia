-- Prove2me | solution 1 for GlobalTheory.FockDecay.hasDerivAt_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:03:53.820171+00:00
-- url     : https://prove2.me/submissions/8c06c466-2115-4ba6-9483-6aa0724dfbde

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_b8.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_FockSingularValues
import Definitions.hex_8c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DilMonomial
import Definitions.hex_d7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGrpDataMapHaar
import Definitions.hex_c8.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FiniteDimKStableSubspaceKFiniteLie
import Definitions.hex_10.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivedAdjoint
import Definitions.hex_fc.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockKsetPreservesHomogeneousDegree
import Definitions.hex_da.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockPolynomialKFiniteBothMembers
import Definitions.hex_c4.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSvd
import Definitions.hex_33.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasDerivAtLogCosh
import Theorems.hex_47.hex_ae.Thm_GlobalTheory_FockDecay_kronOne_apply
import Theorems.hex_a5.hex_9b.Thm_GlobalTheory_FockDecay_kronOne_smul
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_FockDecay_kronOne_mem
import Theorems.hex_d5.hex_a1.Thm_GlobalTheory_FockDecay_emb_expt
import Theorems.hex_59.hex_6f.Thm_GlobalTheory_RealPar_KStabLie_smul_mem_upq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockDecay
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU GlobalTheory.FockAlg GlobalTheory.RealPar Matrix
variable {p q r s : ℕ}
variable {T0 : GrpData (p * r + q * s) (p * s + q * r)} {T1 : GrpData p q} {T2 : GrpData r s}
namespace GlobalTheory.FockDecay
theorem _root_.solution (F : FockData T0 T1 T2) {Y : Mat p q} (hY : Y ∈ upq p q) (P : Pol p q r s) :
    HasDerivAt (fun t : ℝ => F.π (T1.expt (t • Y), 1) (F.ι P)) (F.ι (fockAct1 p q r s Y P)) 0 := by
  have h := F.der _ (kronOne_mem (r := r) (s := s) hY) P
  have hact : omAct p q r s (Matrix.reindex (lineEquiv p q r s).symm (lineEquiv p q r s).symm
      (kronOne p q r s Y)) = fockAct1 p q r s Y := by
    rw [kronOne_apply, ← Matrix.reindex_symm, Equiv.symm_apply_apply]
    rfl
  rw [hact] at h
  convert h using 2 with t
  rw [← kronOne_smul, ← emb_expt F (KStabLie.smul_mem_upq hY t)]
  rfl
end GlobalTheory.FockDecay
