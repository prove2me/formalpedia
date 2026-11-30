-- Prove2me | Theorems.hex_29.hex_e0.Thm_GlobalTheory_Parabolic_isTwoBlock_twoBlocks
-- name    : GlobalTheory.Parabolic.isTwoBlock_twoBlocks
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:31:28.465216+00:00
-- url     : https://prove2.me/theorems/29e01dd7-5694-581d-befb-87aa53c916b0
-- title:
--   Parabolic: is Two Block two Blocks
-- statement:
--   The Parabolic construction uses the is Two Block two Blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IsCuspidalIffCompositions.lean#L316-L319
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IsCuspidalIffCompositions.lean#L316-L319

import Mathlib
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_39.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BlockTriangularOfSubOne
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.L2.DIV GlobalTheory.FiniteGL GlobalTheory.PRep
open scoped TensorProduct
open GlobalTheory GlobalTheory.Parabolic
variable {k : Type} [Field k] {N : ℕ}
variable {h : ℕ} {d : Fin h → ℕ}

theorem GlobalTheory.Parabolic.isTwoBlock_twoBlocks (N r : ℕ) : IsTwoBlock r (twoBlocks N r) := by sorry
