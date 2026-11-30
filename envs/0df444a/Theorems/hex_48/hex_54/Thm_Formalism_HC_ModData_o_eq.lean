-- Prove2me | Theorems.hex_48.hex_54.Thm_Formalism_HC_ModData_o_eq
-- name    : Formalism.HC.ModData.o_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T07:11:32.569779+00:00
-- url     : https://prove2.me/theorems/485410a8-d34f-43cd-978c-44d5bc0756b4
-- title:
--   Mod Data: o eq
-- statement:
--   The Mod Data construction uses the o eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/InertiaGaloisSymmetry/AnyFrame.lean#L162-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/InertiaGaloisSymmetry/AnyFrame.lean#L162-L180

import Definitions.hex_48.hex_f9.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_OfCharFrame
import Definitions.hex_c6.hex_2c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_AnyFrame
import Theorems.hex_52.hex_3d.Thm_Formalism_HC_EvenData_o_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.HC
open Formalism.FrobeniusOrbits
attribute [instance] ModData.grp
open Formalism.HC.ModData
variable (D : ModData)

theorem Formalism.HC.ModData.o_eq : D.frame.o = Nat.card D.ξ.range := by sorry
