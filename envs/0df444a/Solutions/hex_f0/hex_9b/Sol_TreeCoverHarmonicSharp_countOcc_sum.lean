-- Prove2me | solution 1 for TreeCoverHarmonicSharp.countOcc_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:06:57.678341+00:00
-- url     : https://prove2.me/submissions/510ce72e-b376-4905-aba1-6029eb3afb24

import Definitions.hex_59.hex_58.Def_TreeCoverHarmonicSharp_8QCSM9

open TreeCoverHarmonicSharp

theorem solution (V : Fin 4 → Fin 2 → Fin 4) :
    countOcc V 0 + countOcc V 1 + countOcc V 2 + countOcc V 3 = 8 := by
  have h1 : ∀ a : Fin 4,
      (if a = 0 then 1 else 0) + (if a = 1 then 1 else 0) +
      (if a = 2 then 1 else 0) + (if a = 3 then 1 else 0) = 1 := by
    intro a
    match a with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
  unfold countOcc
  have e00 := h1 (V 0 0); have e01 := h1 (V 0 1)
  have e10 := h1 (V 1 0); have e11 := h1 (V 1 1)
  have e20 := h1 (V 2 0); have e21 := h1 (V 2 1)
  have e30 := h1 (V 3 0); have e31 := h1 (V 3 1)
  omega
