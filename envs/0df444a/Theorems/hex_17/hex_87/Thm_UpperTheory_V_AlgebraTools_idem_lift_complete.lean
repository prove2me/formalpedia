-- Prove2me | Theorems.hex_17.hex_87.Thm_UpperTheory_V_AlgebraTools_idem_lift_complete
-- name    : UpperTheory.V.AlgebraTools.idem_lift_complete
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:28:14.360122+00:00
-- url     : https://prove2.me/theorems/178727f5-4eb3-48b0-ae07-c4e2f49e7d0a
-- title:
--   Algebra Tools: idem lift complete
-- statement:
--   The Algebra Tools construction uses the idem lift complete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/IdemLiftComplete.lean#L14-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/IdemLiftComplete.lean#L14-L156

import Mathlib
import Definitions.hex_fe.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IdemLiftComplete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix IsLocalRing TensorProduct
open UpperTheory.V.AlgebraTools

theorem UpperTheory.V.AlgebraTools.idem_lift_complete :
    ∀ {B E : Type} [CommRing B] [Ring E] [Algebra B E] (I : Ideal B) [IsAdicComplete I E] (z : E) (M : ℕ), (z * z - z) ^ M ∈ I • (⊤ : Submodule B E) → ∃ e : E, IsIdempotentElem e ∧ ∀ N : ℕ, ∃ q : B[X], e - (z + (z * z - z) * aeval z q) ∈ I ^ N • (⊤ : Submodule B E) := by sorry
