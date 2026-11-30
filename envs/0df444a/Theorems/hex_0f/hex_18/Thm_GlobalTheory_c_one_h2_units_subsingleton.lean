-- Prove2me | Theorems.hex_0f.hex_18.Thm_GlobalTheory_c_one_h2_units_subsingleton
-- name    : GlobalTheory.c_one_h2_units_subsingleton
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T22:38:15.672265+00:00
-- url     : https://prove2.me/theorems/0f18495a-9e24-5cf8-b138-b6a5375166b7
-- title:
--   Global Theory: c one h2 units subsingleton
-- statement:
--   The Global Theory construction uses the c one h2 units subsingleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/COneH2UnitsSubsingleton.lean#L11-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/COneH2UnitsSubsingleton.lean#L11-L77

import Mathlib
import Definitions.hex_3f.hex_eb.Def_GroundTheory_TateCohomology_CohTrivial
import Definitions.hex_02.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_C1FieldNormSurjectiveStatement
import Definitions.hex_35.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_COnePropertyFiniteExtensionStatement
import Definitions.hex_9b.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_COneH2UnitsSubsingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open CategoryTheory Limits groupCohomology GroundTheory.GroupCoh IntermediateField
open GlobalTheory

theorem GlobalTheory.c_one_h2_units_subsingleton : ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L], (∀ (n d : ℕ) (f : MvPolynomial (Fin n) K), f.IsHomogeneous d → 0 < d → d < n → ∃ x : Fin n → K, x ≠ 0 ∧ MvPolynomial.eval x f = 0) → Subsingleton (groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2) := by sorry
