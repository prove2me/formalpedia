-- Prove2me | solution 2 for GlobalTheory.T.block_casimir_eq_real_casimir
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T20:43:33.068485+00:00
-- url     : https://prove2.me/submissions/df7a4a29-6036-425d-a696-12c33ff700a2

import Mathlib
import Definitions.hex_ca.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockCasimirEqRealCasimir
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_e8.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockCasimirEqRealCasimirStatement
import Theorems.hex_57.hex_52.Thm_GlobalTheory_CasimirCoord_casVal_eq_casK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R S : ℕ) (μ : Ix R S → ℚ), GlobalTheory.BlockReps.casVal μ = GlobalTheory.RealLift.casK μ := by
  first | exact @GlobalTheory.CasimirCoord.casVal_eq_casK | exact GlobalTheory.CasimirCoord.casVal_eq_casK | (intros; apply GlobalTheory.CasimirCoord.casVal_eq_casK <;> assumption)
end _root_.GlobalTheory.T
