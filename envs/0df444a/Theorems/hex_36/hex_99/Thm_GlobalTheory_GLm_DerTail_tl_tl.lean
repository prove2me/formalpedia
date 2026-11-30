-- Prove2me | Theorems.hex_36.hex_99.Thm_GlobalTheory_GLm_DerTail_tl_tl
-- name    : GlobalTheory.GLm.DerTail.tl_tl
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T22:00:36.642678+00:00
-- url     : https://prove2.me/theorems/3699af96-7f02-4109-8794-bd9525577e81
-- title:
--   Der Tail: tl tl
-- statement:
--   The Der Tail construction uses the tl tl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DerTail.lean#L70-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DerTail.lean#L70-L74

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_58.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BernsteinZelevinskyDerivativeGLnEqTwistedSumStatement
import Definitions.hex_b4.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFielStatement
import Definitions.hex_d8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerTail
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.DerTail
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLm.DerTail.tl_tl {i m n : ℕ} (him : i ≤ m) (M : Mt g n) : tl i (tl m M) = tl i M := by sorry
