-- Prove2me | Theorems.hex_21.hex_59.Thm_Formalism_IndefR_Cx_mem_range_adjoint_of_ker_stable
-- name    : Formalism.IndefR.Cx.mem_range_adjoint_of_ker_stable
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:22:06.533146+00:00
-- url     : https://prove2.me/theorems/21596567-009a-50b0-98eb-b1dd6fe88f12
-- title:
--   Cx: mem range adjoint of ker stable
-- statement:
--   The Cx construction uses the mem range adjoint of ker stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/MemRangeAdjointOfKerStable.lean#L13-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/MemRangeAdjointOfKerStable.lean#L13-L25

import Mathlib
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_f5.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_MemRangeAdjointOfKerStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.L2.Indef

theorem Formalism.IndefR.Cx.mem_range_adjoint_of_ker_stable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (Θ : E →ₗ[ℂ] F) (T T' : E →ₗ[ℂ] E) (hT' : T' = LinearMap.adjoint T)
    (hker : ∀ u, Θ u = 0 → Θ (T' u) = 0) {y : E} (hy : y ∈ LinearMap.range (LinearMap.adjoint Θ)) :
    T y ∈ LinearMap.range (LinearMap.adjoint Θ) := by sorry
