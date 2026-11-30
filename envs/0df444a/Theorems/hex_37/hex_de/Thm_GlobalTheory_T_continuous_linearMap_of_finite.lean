-- Prove2me | Theorems.hex_37.hex_de.Thm_GlobalTheory_T_continuous_linearMap_of_finite
-- name    : GlobalTheory.T.continuous_linearMap_of_finite
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T22:04:42.746867+00:00
-- url     : https://prove2.me/theorems/37deb7b9-5684-5cba-83a3-b4f7483bfd06
-- title:
--   T: continuous linear Map of finite
-- statement:
--   The T construction uses the continuous linear Map of finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LinearMapContinuousOfCompactSpaceOfFiniteStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LinearMapContinuousOfCompactSpaceOfFiniteStatement.lean#L5-L6

import Mathlib
import Definitions.hex_da.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearMapContinuousOfCompactSpaceOfFinite
import Mathlib
import Definitions.hex_ed.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearMapContinuousOfCompactSpaceOfFiniteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.continuous_linearMap_of_finite : ∀ {O : Type} [CommRing O] [TopologicalSpace O] [CompactSpace O] {M M' : Type} [AddCommGroup M] [Module O M] [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul O M] [T2Space M] [Module.Finite O M] [AddCommGroup M'] [Module O M'] [TopologicalSpace M'] [IsTopologicalAddGroup M'] [ContinuousSMul O M'] (f : M →ₗ[O] M'), Continuous f := by sorry
