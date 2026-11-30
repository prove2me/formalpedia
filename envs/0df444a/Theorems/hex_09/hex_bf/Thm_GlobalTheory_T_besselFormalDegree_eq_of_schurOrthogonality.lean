-- Prove2me | Theorems.hex_09.hex_bf.Thm_GlobalTheory_T_besselFormalDegree_eq_of_schurOrthogonality
-- name    : GlobalTheory.T.besselFormalDegree_eq_of_schurOrthogonality
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:18:08.404987+00:00
-- url     : https://prove2.me/theorems/09bfeaaa-8045-557c-aa32-2b72befe3c80
-- title:
--   T: bessel Formal Degree eq of schur Orthogonality
-- statement:
--   The T construction uses the bessel Formal Degree eq of schur Orthogonality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselFormalDegreeEqOfSchurOrthogonalityStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselFormalDegreeEqOfSchurOrthogonalityStatement.lean#L7-L8

import Mathlib
import Definitions.hex_04.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFormalDegreeEqOfSchurOrthogonality
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_cf.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFormalDegreeEqOfSchurOrthogonalityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.besselFormalDegree_eq_of_schurOrthogonality : ∀ (k r : ℕ) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (σ : Mat k r → (H →L[ℂ] H)) (μG : Measure (Mt k r)) (d : ℝ) (w : H), SchurH μG σ d → w ≠ 0 → fdegH μG σ w = d := by sorry
