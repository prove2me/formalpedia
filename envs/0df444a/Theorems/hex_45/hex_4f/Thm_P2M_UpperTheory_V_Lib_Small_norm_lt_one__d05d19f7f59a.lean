-- Prove2me | Theorems.hex_45.hex_4f.Thm_P2M_UpperTheory_V_Lib_Small_norm_lt_one__d05d19f7f59a
-- name    : P2M_UpperTheory_V_Lib_Small_norm_lt_one__d05d19f7f59a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:23:14.551778+00:00
-- url     : https://prove2.me/theorems/454f6226-e9fb-47b4-a47d-68adf9d55a93
-- title:
--   P2 M Upper Theory V Lib Small norm lt one  d05d19f7f59a: P2 M Upper Theory V Lib Small norm lt one  d05d19f7f59a
-- statement:
--   The P2 M Upper Theory V Lib Small norm lt one  d05d19f7f59a construction uses the P2 M Upper Theory V Lib Small norm lt one  d05d19f7f59a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IntegralityNearIdentity/IsIntegralOfNormLe.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IntegralityNearIdentity/IsIntegralOfNormLe.lean#L32-L35

import Mathlib
import Definitions.hex_39.hex_fc.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemOfCoeff
import Definitions.hex_17.hex_ac.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EigenMem
import Definitions.hex_1d.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ProdMulMem
import Definitions.hex_86.hex_97.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsIntegralOfNormLe
import Definitions.hex_79.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLtOne
import Definitions.hex_e8.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IntegralityNearIdentity_IsIntegralOfNormLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Lib UpperTheory.V.Lib.Small

theorem P2M_UpperTheory_V_Lib_Small_norm_lt_one__d05d19f7f59a {l : ℕ} [Fact l.Prime] {O R : Type} [CommRing O] [Algebra ℤ_[l] O]
    [Algebra O (PadicAlgCl l)] [IsScalarTower ℤ_[l] O (PadicAlgCl l)] [CommRing R] [IsLocalRing R] [Algebra O R]
    (y : R →ₐ[O] PadicAlgCl l) (a : R) (ha : a ∈ IsLocalRing.maximalIdeal R) : ‖y a‖ < 1 := by sorry

alias «UpperTheory».«V».«Lib».«Small».«norm_lt_one'» := P2M_UpperTheory_V_Lib_Small_norm_lt_one__d05d19f7f59a
