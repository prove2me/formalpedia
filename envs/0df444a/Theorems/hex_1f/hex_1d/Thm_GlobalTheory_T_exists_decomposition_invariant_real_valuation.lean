-- Prove2me | Theorems.hex_1f.hex_1d.Thm_GlobalTheory_T_exists_decomposition_invariant_real_valuation
-- name    : GlobalTheory.T.exists_decomposition_invariant_real_valuation
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T15:11:18.073732+00:00
-- url     : https://prove2.me/theorems/1f1dd06c-0e67-57e6-96ef-1c1eb0043ece
-- title:
--   T: exists decomposition invariant real valuation
-- statement:
--   The T construction uses the exists decomposition invariant real valuation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDecompositionInvariantRealValuationStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDecompositionInvariantRealValuationStatement.lean#L8-L9

import Mathlib
import Definitions.hex_f4.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDecompositionInvariantRealValuation
import Mathlib
import Definitions.hex_80.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemCycAlgOfPow
import Definitions.hex_b0.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDecompositionInvariantRealValuationStatement
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.RecOne GlobalTheory.AlmostEt
open scoped Matrix NNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_decomposition_invariant_real_valuation : ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω), OverL l A → ∃ v : Valuation Ω ℝ≥0, (∀ x : Ω, v x ≤ 1 ↔ x ∈ A) ∧ (∀ s ∈ Dec (F := ℚ) A, ∀ x : Ω, v (s x) = v x) ∧ 0 < v (l : Ω) ∧ v (l : Ω) < 1 := by sorry
