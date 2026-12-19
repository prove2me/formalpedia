-- Prove2me | solution 1 for InfoDesignGames.Existence.theorem_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T02:20:15.894393+00:00
-- url     : https://prove2.me/submissions/7dd4574a-2f0c-475e-bf6b-68d4e6dc62bc
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_29.hex_7f.Def_InfoDesignGames_Existence_Model
import Theorems.hex_bd.hex_f2.Thm_InfoDesignGames_Existence_simon_zame_selection
import Theorems.hex_85.hex_40.Thm_InfoDesignGames_Existence_lift_selection
set_option autoImplicit false
open InfoDesignGames.Existence

theorem solution (G : Game) :
    ∃ (τ : Profile G → Outcome G) (ζ : MixedProfile G),
      IsEquilibrium G τ ζ := by
  obtain ⟨U, hU, hsel, ζ, hζ⟩ := simon_zame_selection G
  obtain ⟨τ, hm, hE, _, hN⟩ := lift_selection G U hU hsel ζ hζ
  exact ⟨τ, ζ, hm, hE, hN⟩
