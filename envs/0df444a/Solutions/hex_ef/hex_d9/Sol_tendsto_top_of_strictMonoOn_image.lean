-- Prove2me | solution 1 for tendsto_top_of_strictMonoOn_image
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:42:43.995804+00:00
-- url     : https://prove2.me/submissions/64db8baf-7987-4e81-8977-5b4c9aa78e22

import Mathlib
import Definitions.hex_7b.hex_f0.Def_OneMfld_TransitionMono

set_option autoImplicit true
open Set Filter Topology
theorem _root_.solution {p v q w : NNReal} (hpv : p < v)
    {f : NNReal → NNReal} (hm : StrictMonoOn f (Ioo p v))
    (himg : f '' Ioo p v = Ioo q w) :
    Tendsto f (𝓝[<] v) (𝓝 w) := by
  have hne : (Ioo p v).Nonempty := nonempty_Ioo.2 hpv
  have hqw : q < w := nonempty_Ioo.1 (himg ▸ hne.image f)
  have hbdd : BddAbove (f '' Ioo p v) := himg ▸ bddAbove_Ioo
  have h := MonotoneOn.tendsto_nhdsWithin_Ioo_left hne hm.monotoneOn hbdd
  rwa [himg, csSup_Ioo hqw] at h
