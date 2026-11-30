-- Prove2me | Theorems.hex_2c.hex_69.Thm_GlobalTheory_T_algebra_trace_map_of_cokernel_killed_by_scalar
-- name    : GlobalTheory.T.algebra_trace_map_of_cokernel_killed_by_scalar
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:45:01.382381+00:00
-- url     : https://prove2.me/theorems/2c69c79c-b70c-55d1-952f-19fe9f7d3621
-- title:
--   T: algebra trace map of cokernel killed by scalar
-- statement:
--   The T construction uses the algebra trace map of cokernel killed by scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraTraceMapOfCokernelKilledByScalarStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraTraceMapOfCokernelKilledByScalarStatement.lean#L6-L7

import Mathlib
import Definitions.hex_7c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraTraceMapOfCokernelKilledByScalar
import Mathlib
import Definitions.hex_4a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraTraceMapOfCokernelKilledByScalarStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.algebra_trace_map_of_cokernel_killed_by_scalar : ∀ (S A B : Type) [CommRing S] [IsDomain S] [CommRing A] [Algebra S A] [Module.Free S A] [Module.Finite S A] [CommRing B] [Algebra S B] [Module.Free S B] [Module.Finite S B] (φ : A →ₐ[S] B), Function.Injective φ → ∀ s : S, s ≠ 0 → (∀ b : B, s • b ∈ φ.range) → ∀ x : A, Algebra.trace S B (φ x) = Algebra.trace S A x := by sorry
