-- Prove2me | Theorems.hex_26.hex_05.Thm_GlobalTheory_GroupAlg_center_mem_span_classSums
-- name    : GlobalTheory.GroupAlg.center_mem_span_classSums
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:58:53.245165+00:00
-- url     : https://prove2.me/theorems/26058875-6a5c-4be6-b936-eab9e3ba804c
-- title:
--   Group Alg: center mem span class Sums
-- statement:
--   The Group Alg construction uses the center mem span class Sums property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CenterMonoidAlgebraLeSpanCentralIntegral.lean#L70-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CenterMonoidAlgebraLeSpanCentralIntegral.lean#L70-L71

import Mathlib
import Definitions.hex_7c.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CenterMonoidAlgebraLeSpanCentralIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem GlobalTheory.GroupAlg.center_mem_span_classSums : ∀ (R G : Type) [CommRing R] [Group G] [Finite G] (z : MonoidAlgebra R G), z ∈ Subalgebra.center R (MonoidAlgebra R G) → z ∈ Submodule.span R ((MonoidAlgebra.mapRingHom G (Int.castRingHom R)) '' {c : MonoidAlgebra ℤ G | ∀ a, c * a = a * c}) := by sorry
