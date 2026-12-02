-- Prove2me | Theorems.hex_35.hex_e5.Thm_GlobalTheory_T_haar_lie_nilpotent_coordinates
-- name    : GlobalTheory.T.haar_lie_nilpotent_coordinates
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:21:29.256244+00:00
-- url     : https://prove2.me/theorems/35e59c4f-6da3-504a-ad6b-8309da3d2b3f
-- title:
--   T: haar lie nilpotent coordinates
-- statement:
--   The T construction uses the haar lie nilpotent coordinates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarLieNilpotentCoordinatesStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarLieNilpotentCoordinatesStatement.lean#L7-L8

import Mathlib
import Definitions.hex_0d.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieNilpotentCoordinates
import Definitions.hex_7b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NCoords
import Definitions.hex_bb.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieNilpotentCoordinatesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass
open scoped TensorProduct ENNReal nonZeroDivisors
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.haar_lie_nilpotent_coordinates : ∀ (k r : ℕ), IsHaarOn (Nset k r) (haarLie (Nset k r) 1) ∧ Set.InjOn (nCoords k r) {x | Matrix.of x ∈ Nset k r} ∧ Set.SurjOn (nCoords k r) {x | Matrix.of x ∈ Nset k r} Set.univ ∧ (haarLie (Nset k r) 1).map (nCoords k r) = (2 : ℝ≥0∞) ^ (r * (r - 1) + r * (k + 1)) • volume := by sorry
