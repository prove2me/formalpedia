-- Prove2me | Theorems.hex_39.hex_5c.Thm_GlobalTheory_T_subsingleton_invariantDifferentials_of_etale
-- name    : GlobalTheory.T.subsingleton_invariantDifferentials_of_etale
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:09:57.982542+00:00
-- url     : https://prove2.me/theorems/395cf40c-7304-5a0b-9ffe-16b59ed72341
-- title:
--   T: subsingleton invariant Differentials of etale
-- statement:
--   The T construction uses the subsingleton invariant Differentials of etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubsingletonInvariantDifferentialsOfEtaleStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubsingletonInvariantDifferentialsOfEtaleStatement.lean#L8-L9

import Mathlib
import Definitions.hex_4a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonInvariantDifferentialsOfEtale
import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_57.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonInvariantDifferentialsOfEtaleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.subsingleton_invariantDifferentials_of_etale : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p] (G : PDivGroup p k), G.IsEt → Subsingleton G.omega ∧ Subsingleton G.dual.dual.omega := by sorry
