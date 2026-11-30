-- Prove2me | Theorems.hex_14.hex_c1.Thm_GlobalTheory_ClosedMatGroup_skew_of_exp_smul_mem
-- name    : GlobalTheory.ClosedMatGroup.skew_of_exp_smul_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:48:06.522507+00:00
-- url     : https://prove2.me/theorems/14c1fbf4-710c-5130-b595-51a61e342b15
-- title:
--   Closed Mat Group: skew of exp smul mem
-- statement:
--   The Closed Mat Group construction uses the skew of exp smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoordsSecondKindFormPreservingGroup.lean#L138-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoordsSecondKindFormPreservingGroup.lean#L138-L158

import Mathlib
import Definitions.hex_50.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedMatrixSubgroupTheorem
import Definitions.hex_39.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordsSecondKindFormPreservingGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology Matrix
open GlobalTheory GlobalTheory.ClosedMatGroup

theorem GlobalTheory.ClosedMatGroup.skew_of_exp_smul_mem {m : ℕ} (A Z : Matrix (Fin m) (Fin m) ℂ)
    (hZ : ∀ t : ℝ, NormedSpace.exp (t • Z) ∈ {X : Matrix (Fin m) (Fin m) ℂ | Xᴴ * A * X = A}) :
    Zᴴ * A + A * Z = 0 := by sorry
