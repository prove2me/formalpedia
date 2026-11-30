-- Prove2me | Theorems.hex_2a.hex_81.Thm_tendsto_bot_of_strictAntiOn_image
-- name    : tendsto_bot_of_strictAntiOn_image
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:24:34.37639+00:00
-- url     : https://prove2.me/theorems/2a81b32f-5e8f-416b-a077-305969f9c75b
-- title:
--   tendsto bot of strict Anti On image: tendsto bot of strict Anti On image
-- statement:
--   A strictly antitone map of `Ioo p v` onto `Ioo q w` tends to `w` at the bottom end.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/TwoComponents.lean#L18-L26
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/TwoComponents.lean#L18-L26

import Mathlib
import Definitions.hex_56.hex_69.Def_OneMfld_Outer
import Definitions.hex_7b.hex_f0.Def_OneMfld_TransitionMono
import Definitions.hex_aa.hex_7f.Def_OneMfld_GlueCore
import Definitions.hex_b8.hex_c8.Def_OneMfld_TwoComponents
set_option autoImplicit true
open Set Filter Topology

theorem tendsto_bot_of_strictAntiOn_image {p v q w : NNReal} (hpv : p < v)
    {f : NNReal → NNReal} (hm : StrictAntiOn f (Ioo p v))
    (himg : f '' Ioo p v = Ioo q w) :
    Tendsto f (𝓝[>] p) (𝓝 w) := by sorry
