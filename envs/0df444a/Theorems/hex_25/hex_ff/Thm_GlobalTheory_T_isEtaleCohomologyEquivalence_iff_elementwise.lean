-- Prove2me | Theorems.hex_25.hex_ff.Thm_GlobalTheory_T_isEtaleCohomologyEquivalence_iff_elementwise
-- name    : GlobalTheory.T.isEtaleCohomologyEquivalence_iff_elementwise
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:38:31.221975+00:00
-- url     : https://prove2.me/theorems/25ffd4fd-edc1-5690-8f1f-cc3cbfe99318
-- title:
--   T: is Etale Cohomology Equivalence iff elementwise
-- statement:
--   The T construction uses the is Etale Cohomology Equivalence iff elementwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsEtaleCohomologyEquivalenceIffElementwiseStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsEtaleCohomologyEquivalenceIffElementwiseStatement.lean#L7-L8

import Mathlib
import Definitions.hex_1a.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEtaleCohomologyEquivalenceIffElementwise
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_88.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEtaleCohomologyEquivalenceIffElementwiseStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isEtaleCohomologyEquivalence_iff_elementwise : ∀ (R : Type) [CommRing R] (F : Shv R) (E E' : Spc) (f : E ⟶ E'), Eqv R f F ↔ SurjH ((HC R F).map f.op) ∧ InjH ((HC R F).map f.op) := by sorry
