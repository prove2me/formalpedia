-- Prove2me | Theorems.hex_37.hex_eb.Thm_UpperTheory_Top_kerChiAny
-- name    : UpperTheory.Top.kerChiAny
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:17:05.535585+00:00
-- url     : https://prove2.me/theorems/37ebae19-1ad3-5e25-9502-f13064e82c1c
-- title:
--   Top: ker Chi Any
-- statement:
--   The Top construction uses the ker Chi Any property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CharacterBoxes/KerChiAny.lean#L104-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CharacterBoxes/KerChiAny.lean#L104-L141

import Definitions.hex_1c.hex_d5.Def_Development_AutomorphicArithmetic_CharacterBoxes_TwistForm
import Definitions.hex_43.hex_e6.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_AnyLevel
import Definitions.hex_f7.hex_23.Def_Development_AutomorphicArithmetic_CharacterBoxes_KerChiAny
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.HC Formalism.FrobeniusOrbits UpperTheory.Top

theorem UpperTheory.Top.kerChiAny :
    ∀ (ψ : PChar) (e q d : ℕ) (hH : HostHyp q d) (hc : Nat.Coprime ψ.N (q * d)) (he : 2 ≤ e)
      (hs : ∀ l : ℕ, l.Prime → l ≠ 2 → l ∣ ψ.N → jacobiSym (-(d : ℤ)) l = 1),
      KerChi ψ (AnyGrp.host (Subgroup.zpowers ψ.χ) e hH hc he hs) := by sorry
