-- Prove2me | Theorems.hex_32.hex_8e.Thm_GlobalTheory_T_integral_eq_of_quotientMeasures_besselUnitary
-- name    : GlobalTheory.T.integral_eq_of_quotientMeasures_besselUnitary
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:25:01.668327+00:00
-- url     : https://prove2.me/theorems/328eece5-1a32-5e3e-b524-e512cec01013
-- title:
--   T: integral eq of quotient Measures bessel Unitary
-- statement:
--   The T construction uses the integral eq of quotient Measures bessel Unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegralEqOfQuotientMeasuresBesselUnitaryStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegralEqOfQuotientMeasuresBesselUnitaryStatement.lean#L10-L11

import Mathlib
import Definitions.hex_73.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralEqOfQuotientMeasuresBesselUnitary
import Definitions.hex_7b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NCoords
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_50.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralEqOfQuotientMeasuresBesselUnitaryStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.SnMass
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integral_eq_of_quotientMeasures_besselUnitary : ∀ (k r : ℕ) (R : Set (Mat k r)) (μG μR ν ν' : Measure (Mt k r)), IsClosedSub k r R → IsHaarOn (GG k r) μG → IsHaarOn R μR → IsUnimod R μR → IsQuotMeas μG μR ν → IsQuotMeas μG μR ν' → ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (F : Mat k r → V), ContinuousOn F (GG k r) → (∀ ρ ∈ R, ∀ x ∈ GG k r, F (ρ * x) = F x) → (Integrable (fun x : Mt k r => F (Matrix.of x)) ν ↔ Integrable (fun x : Mt k r => F (Matrix.of x)) ν') ∧ ∫ x, F (Matrix.of x) ∂ν = ∫ x, F (Matrix.of x) ∂ν' := by sorry
