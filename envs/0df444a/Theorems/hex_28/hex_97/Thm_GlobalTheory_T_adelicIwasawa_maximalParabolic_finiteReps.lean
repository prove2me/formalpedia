-- Prove2me | Theorems.hex_28.hex_97.Thm_GlobalTheory_T_adelicIwasawa_maximalParabolic_finiteReps
-- name    : GlobalTheory.T.adelicIwasawa_maximalParabolic_finiteReps
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T21:20:57.45048+00:00
-- url     : https://prove2.me/theorems/28977835-03c7-526d-9177-f8d07227c75a
-- title:
--   T: adelic Iwasawa maximal Parabolic finite Reps
-- statement:
--   The T construction uses the adelic Iwasawa maximal Parabolic finite Reps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicIwasawaMaximalParabolicFiniteRepsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicIwasawaMaximalParabolicFiniteRepsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_96.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicIwasawaMaximalParabolicFiniteReps
import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_ff.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicIwasawaMaximalParabolicFiniteRepsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adelicIwasawa_maximalParabolic_finiteReps : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a r : ℕ) (L : Subgroup (GL (Fin a) (Af E))), IsOpen (L : Set (GL (Fin a) (Af E))) → ∃ T : Finset (GL (Fin a) (Af E)), ∀ g : GA E a, ∃ (y : BlockIx a r → Ad E) (m : GA E a), (∀ i j : Fin a, ((i : ℕ) < r ↔ (j : ℕ) < r) ∨ m.1 i j = 0) ∧ ∃ t ∈ T, ∃ k : Kinf E a, ∃ l ∈ L, g = unip y * m * finGL E a t * infGL E a (Unitary.toUnits k) * finGL E a l := by sorry
