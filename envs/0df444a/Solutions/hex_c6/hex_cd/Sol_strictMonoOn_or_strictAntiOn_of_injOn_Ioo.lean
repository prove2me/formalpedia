-- Prove2me | solution 1 for strictMonoOn_or_strictAntiOn_of_injOn_Ioo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:37:54.521271+00:00
-- url     : https://prove2.me/submissions/5b43eded-5d82-4e91-a58e-7bedf0811561

import Mathlib
import Definitions.hex_7b.hex_f0.Def_OneMfld_TransitionMono

set_option autoImplicit true
open Set Filter Topology
theorem _root_.solution {p v : NNReal}
    {f : NNReal → NNReal} (hc : ContinuousOn f (Ioo p v)) (hi : InjOn f (Ioo p v)) :
    StrictMonoOn f (Ioo p v) ∨ StrictAntiOn f (Ioo p v) := by
  by_cases hpv : p < v
  · exact ContinuousOn.strictMonoOn_of_injOn_Ioo hpv hc hi
  · left
    intro x hx
    simp [Ioo_eq_empty hpv] at hx
