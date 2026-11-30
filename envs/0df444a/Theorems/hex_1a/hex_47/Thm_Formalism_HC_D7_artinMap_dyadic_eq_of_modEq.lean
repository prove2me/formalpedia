-- Prove2me | Theorems.hex_1a.hex_47.Thm_Formalism_HC_D7_artinMap_dyadic_eq_of_modEq
-- name    : Formalism.HC.D7.artinMap_dyadic_eq_of_modEq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T19:39:58.667231+00:00
-- url     : https://prove2.me/theorems/1a47d1ba-a966-4083-a284-65864bd9dba5
-- title:
--   D7: artin Map dyadic eq of mod Eq
-- statement:
--   The D7 construction uses the artin Map dyadic eq of mod Eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/ArtinMapSecondEqJacobiSymOfModEq.lean#L188-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/ArtinMapSecondEqJacobiSymOfModEq.lean#L188-L200

import Definitions.hex_55.hex_05.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_ArtinMapSecondEqJacobiSym
import Definitions.hex_c4.hex_d2.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_ArtinMapSecondEqJacobiSymOfModEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.HC Formalism.HC.D7
open Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition
variable {q d : ℕ} (e : ℕ) (hH : HostHyp q d)
include hH

theorem Formalism.HC.D7.artinMap_dyadic_eq_of_modEq (u : (ZMod (2 ^ (e + 2) * q * d))ˣ) {y : ℕ}
    (hu : (u : ZMod (2 ^ (e + 2) * q * d)).val ≡ y [MOD 2 ^ (e + 2)]) (v : (ZMod (2 ^ (e + 2)))ˣ)
    (hv : (v : ZMod (2 ^ (e + 2))) = (y : ZMod (2 ^ (e + 2)))) : (art0 e hH u).2 = hcl e v := by sorry
