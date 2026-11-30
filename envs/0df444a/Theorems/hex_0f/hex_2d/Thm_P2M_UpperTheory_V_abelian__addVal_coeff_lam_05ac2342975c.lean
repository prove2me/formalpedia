-- Prove2me | Theorems.hex_0f.hex_2d.Thm_P2M_UpperTheory_V_abelian__addVal_coeff_lam_05ac2342975c
-- name    : P2M_UpperTheory_V_abelian__addVal_coeff_lam_05ac2342975c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:42:02.02715+00:00
-- url     : https://prove2.me/theorems/0f2d793c-ff6d-51ed-b66a-249171c3fc52
-- title:
--   P2 M Upper Theory V abelian  add Val coeff lam 05ac2342975c: P2 M Upper Theory V abelian  add Val coeff lam 05ac2342975c
-- statement:
--   The P2 M Upper Theory V abelian  add Val coeff lam 05ac2342975c construction uses the P2 M Upper Theory V abelian  add Val coeff lam 05ac2342975c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/LocalRingsCompletion/IsCharOneOfSubsingleton.lean#L160-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/LocalRingsCompletion/IsCharOneOfSubsingleton.lean#L160-L164

import Mathlib
import Definitions.hex_3f.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_IsCharOneOfSubsingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries IsLocalRing
open UpperTheory UpperTheory.V UpperTheory.V.abelian₂
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem P2M_UpperTheory_V_abelian__addVal_coeff_lam_05ac2342975c (f : O⟦X⟧) : IsDiscreteValuationRing.addVal O (coeff (lam f) f) = mu f := by sorry

alias «UpperTheory».«V».«abelian₂».«addVal_coeff_lam» := P2M_UpperTheory_V_abelian__addVal_coeff_lam_05ac2342975c
