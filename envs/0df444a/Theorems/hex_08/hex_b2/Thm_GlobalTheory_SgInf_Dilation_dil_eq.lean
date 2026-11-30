-- Prove2me | Theorems.hex_08.hex_b2.Thm_GlobalTheory_SgInf_Dilation_dil_eq
-- name    : GlobalTheory.SgInf.Dilation.dil_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:08:38.600624+00:00
-- url     : https://prove2.me/theorems/08b21ab1-cc7c-426a-9ebd-f62e15867754
-- title:
--   Dilation: dil eq
-- statement:
--   The Dilation construction uses the dil eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselRootDilationNormalizesContractsUnipotent.lean#L20-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselRootDilationNormalizesContractsUnipotent.lean#L20-L20

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_13.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentUpperFacts
import Definitions.hex_b0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselRootDilationNormalizesContractsUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.Dilation
variable {k r : ℕ}

theorem GlobalTheory.SgInf.Dilation.dil_eq (τ : ℝ) : dil k r τ = Matrix.diagonal (dd k r τ) := by sorry
