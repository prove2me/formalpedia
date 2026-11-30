-- Prove2me | Theorems.hex_35.hex_e5.Thm_P2M_UpperTheory_V_abelian__mem_max_pow_ac8e4362233f
-- name    : P2M_UpperTheory_V_abelian__mem_max_pow_ac8e4362233f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:42:18.76196+00:00
-- url     : https://prove2.me/theorems/35e50168-dd05-5035-b9e6-4ec758025804
-- title:
--   P2 M Upper Theory V abelian  mem max pow ac8e4362233f: P2 M Upper Theory V abelian  mem max pow ac8e4362233f
-- statement:
--   The P2 M Upper Theory V abelian  mem max pow ac8e4362233f construction uses the P2 M Upper Theory V abelian  mem max pow ac8e4362233f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/LocalRingsCompletion/MemMaxPow.lean#L23-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/LocalRingsCompletion/MemMaxPow.lean#L23-L68

import Definitions.hex_3f.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_IsCharOneOfSubsingleton
import Definitions.hex_e5.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_MemMaxPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries IsLocalRing UpperTheory.V.abelian₂
open IsDiscreteValuationRing (addVal)
open scoped Pointwise TensorProduct Topology

theorem P2M_UpperTheory_V_abelian__mem_max_pow_ac8e4362233f :
    ∀ (O : Type) [CommRing O] [IsLocalRing O] (f : O⟦X⟧) (n : ℕ),
      f ∈ maximalIdeal O⟦X⟧ ^ n ↔ ∀ i, coeff i f ∈ maximalIdeal O ^ (n - i) := by sorry

alias «UpperTheory».«V».«abelian₂».«mem_max_pow» := P2M_UpperTheory_V_abelian__mem_max_pow_ac8e4362233f
