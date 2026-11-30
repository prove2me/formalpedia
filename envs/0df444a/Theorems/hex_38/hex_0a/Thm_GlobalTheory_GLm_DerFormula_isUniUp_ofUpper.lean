-- Prove2me | Theorems.hex_38.hex_0a.Thm_GlobalTheory_GLm_DerFormula_isUniUp_ofUpper
-- name    : GlobalTheory.GLm.DerFormula.isUniUp_ofUpper
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T21:19:16.412201+00:00
-- url     : https://prove2.me/theorems/380a3581-ecd2-4896-b847-313d6a611fb3
-- title:
--   Der Formula: is Uni Up of Upper
-- statement:
--   The Der Formula construction uses the is Uni Up of Upper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BernsteinZelevinskyDerivativeGLnEqTwistedSum.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BernsteinZelevinskyDerivativeGLnEqTwistedSum.lean#L30-L35

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_41.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BernsteinZelevinskyDerivativeGLnEqTwistedSum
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
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.DerFormula
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLm.DerFormula.isUniUp_ofUpper {N : ℕ} (f : {p : Fin N × Fin N // p.1 < p.2} → ZMod g) : IsUniUp (ofUpper f) := by sorry
