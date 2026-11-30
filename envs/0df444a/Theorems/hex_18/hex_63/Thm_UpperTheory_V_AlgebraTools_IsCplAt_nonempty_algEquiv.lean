-- Prove2me | Theorems.hex_18.hex_63.Thm_UpperTheory_V_AlgebraTools_IsCplAt_nonempty_algEquiv
-- name    : UpperTheory.V.AlgebraTools.IsCplAt.nonempty_algEquiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:29:18.817199+00:00
-- url     : https://prove2.me/theorems/18635022-198a-4b54-9a85-a8eb3e6d6f77
-- title:
--   Is Cpl At: nonempty alg Equiv
-- statement:
--   The Is Cpl At construction uses the nonempty alg Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaCplUniq.lean#L7-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaCplUniq.lean#L7-L27

import Mathlib
import Definitions.hex_95.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IsCplAtSelf
import Definitions.hex_2c.hex_d3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCplLift
import Definitions.hex_c1.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCplUniq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.AlgebraTools

theorem UpperTheory.V.AlgebraTools.IsCplAt.nonempty_algEquiv :
    ∀ (R : Type) [CommRing R] (p : Ideal R) (B : Type) [CommRing B] [IsLocalRing B] [Algebra R B] (B' : Type) [CommRing B'] [IsLocalRing B'] [Algebra R B'],
      IsCplAt R p B → IsCplAt R p B' → Nonempty (B ≃ₐ[R] B') := by sorry
