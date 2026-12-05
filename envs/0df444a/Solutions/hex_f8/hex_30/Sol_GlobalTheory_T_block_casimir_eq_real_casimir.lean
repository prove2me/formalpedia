-- Prove2me | solution 1 for GlobalTheory.T.block_casimir_eq_real_casimir
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:34:23.659394+00:00
-- url     : https://prove2.me/submissions/8e38ed3a-2a3e-4466-8636-265182e04c26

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
theorem solution : ∀ (R S : ℕ) (μ : Ix R S → ℚ), GlobalTheory.BlockReps.casVal μ = GlobalTheory.RealLift.casK μ := by
  first | exact @GlobalTheory.CasimirCoord.casVal_eq_casK | exact GlobalTheory.CasimirCoord.casVal_eq_casK | (intros; apply GlobalTheory.CasimirCoord.casVal_eq_casK <;> assumption)
