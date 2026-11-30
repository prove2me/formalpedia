-- Prove2me | Theorems.hex_30.hex_63.Thm_UpperTheory_V_Stk_sumEl_add
-- name    : UpperTheory.V.Stk.sumEl_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:20:50.815557+00:00
-- url     : https://prove2.me/theorems/30633d4c-993e-43a7-96d0-c9c853dbf188
-- title:
--   Stk: sum El add
-- statement:
--   The Stk construction uses the sum El add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerElements/SamePrimesMulPow.lean#L61-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerElements/SamePrimesMulPow.lean#L61-L63

import Definitions.hex_15.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_MapGenBChar
import Definitions.hex_56.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_SamePrimesMulPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open UpperTheory UpperTheory.V UpperTheory.V.Stk
open UpperTheory.V.Bern
variable {G Γ : Type} [Group G] [Group Γ]

theorem UpperTheory.V.Stk.sumEl_add {R : Type} [CommRing R] {M : ℕ} [NeZero M] (φ : (ZMod M)ˣ →* Γ) (f g : ZMod M → R) :
    sumEl φ (fun b => f b + g b) = sumEl φ f + sumEl φ g := by sorry
