-- Prove2me | Theorems.hex_32.hex_96.Thm_GlobalTheory_GLm_ParBasic_isUniUp_mul
-- name    : GlobalTheory.GLm.ParBasic.isUniUp_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T19:28:18.786358+00:00
-- url     : https://prove2.me/theorems/32965c0f-ec60-4f9e-859a-463701dbb938
-- title:
--   Par Basic: is Uni Up mul
-- statement:
--   The Par Basic construction uses the is Uni Up mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BlockParabolicUnitriangularSubgroupsGLnPrimeFiel.lean#L141-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BlockParabolicUnitriangularSubgroupsGLnPrimeFiel.lean#L141-L155

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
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
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.ParBasic
variable {g : ℕ} [Fact g.Prime] {a b : ℕ}

theorem GlobalTheory.GLm.ParBasic.isUniUp_mul {n : ℕ} (x y : Mt g n) (hx : IsUniUp x) (hy : IsUniUp y) : IsUniUp (x * y) := by sorry
