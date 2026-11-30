-- Prove2me | Theorems.hex_10.hex_4d.Thm_GlobalTheory_GLm_GGSum_wh_mul_left
-- name    : GlobalTheory.GLm.GGSum.wh_mul_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:47:17.620616+00:00
-- url     : https://prove2.me/theorems/104dde18-6170-587d-9934-ccaf26b15dcd
-- title:
--   GGSum: wh mul left
-- statement:
--   The GGSum construction uses the wh mul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BlockDiagonalWithIdentityGLEqOneIff.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BlockDiagonalWithIdentityGLEqOneIff.lean#L50-L53

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_f9.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerJacquetIdempotentsPropertiesPrimeFieldStatement
import Definitions.hex_f2.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerDimensionHarishChandraInductionMulStatement
import Definitions.hex_58.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BernsteinZelevinskyDerivativeGLnEqTwistedSumStatement
import Definitions.hex_b6.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicClassFunBlockDiagonalEqSumDerivativesStatement
import Definitions.hex_0c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockDiagonalWithIdentityGLEqOneIff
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
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.GGSum
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLm.GGSum.wh_mul_left (ψ : AddChar (ZMod g) ℂ) {n : ℕ} (c : ℂ) (f : Gn g n → ℂ) :
    wh ψ (fun x => c * f x) = c * wh ψ f := by sorry
