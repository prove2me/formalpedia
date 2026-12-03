-- Prove2me | solution 1 for TwoMasterRoommates.Capped.Supplement.lemma_C_2
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:10:07.484735+00:00
-- url     : https://prove2.me/submissions/1a939165-69d4-4e7e-9f84-a96b899f599a

import Definitions.hex_25.hex_58.Def_TwoMasterRoommates_Capped_Supplement_OneMaster

set_option autoImplicit false

open TwoMasterRoommates.Capped.Supplement

theorem solution {N : ℕ} (I : OneMasterInstance N) (M : Fin N → Fin N)
    (hM : I.IsStable M) (t : ℤ) (f g : Fin N)
    (hf : I.isOut f = false) (hg : I.isOut g = false)
    (hft : I.ρ f ≤ t) (hgt : I.ρ g ≤ t)
    (hMf : t < I.ρ (M f)) (hMg : t < I.ρ (M g)) :
    f = g := by
  by_contra hne
  apply hM.2 f g
  refine ⟨hne, ?_, ?_⟩
  · simpa only [OneMasterInstance.r, hf, Bool.false_eq_true, ↓reduceIte] using
      lt_of_le_of_lt hgt hMf
  · simpa only [OneMasterInstance.r, hg, Bool.false_eq_true, ↓reduceIte] using
      lt_of_le_of_lt hft hMg
