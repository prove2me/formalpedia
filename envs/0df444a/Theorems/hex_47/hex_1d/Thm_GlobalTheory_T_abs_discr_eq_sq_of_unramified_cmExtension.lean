-- Prove2me | Theorems.hex_47.hex_1d.Thm_GlobalTheory_T_abs_discr_eq_sq_of_unramified_cmExtension
-- name    : GlobalTheory.T.abs_discr_eq_sq_of_unramified_cmExtension
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:18:23.428627+00:00
-- url     : https://prove2.me/theorems/471d2f45-e5bb-5750-860d-741323dfcf83
-- title:
--   T: abs discr eq sq of unramified cm Extension
-- statement:
--   The T construction uses the abs discr eq sq of unramified cm Extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AbsDiscrEqSqOfUnramifiedCmExtensionStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AbsDiscrEqSqOfUnramifiedCmExtensionStatement.lean#L7-L8

import Mathlib
import Definitions.hex_41.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AbsDiscrEqSqOfUnramifiedCmExtension
import Definitions.hex_21.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImV
import Definitions.hex_ec.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AbsDiscrEqSqOfUnramifiedCmExtensionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.SkewVol
open scoped TensorProduct ENNReal nonZeroDivisors Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.abs_discr_eq_sq_of_unramified_cmExtension : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → Algebra.FormallyUnramified (𝓞 F) (𝓞 E) → |(discr E : ℝ)| = |(discr F : ℝ)| ^ 2 := by sorry
