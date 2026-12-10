-- Prove2me | solution 3 for TenChallenges.challenge_04
-- status  : ACCEPTED   (disprove)
-- author  : @Max Petersen
-- created : 2026-12-09T23:11:13.413238+00:00
-- url     : https://prove2.me/submissions/b5297abd-a4ae-41a1-937f-588940feb7c7

/- Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license. -/
import Definitions.hex_e1.hex_14.Def_TenChallenges_Challenge_04
import Theorems.hex_0f.hex_7f.Thm_TenChallenges_challenge_04_disproof
open SimpleGraph

theorem solution :
    ¬ (∀ {W V : Type} [Fintype W] [Fintype V] [Nonempty V]
      (H : SimpleGraph W) (G : SimpleGraph V),
      (∃ X Y : Set W, H.IsBipartiteWith X Y ∧ X ∪ Y = Set.univ) →
      SidorenkoFor H G) :=
  TenChallenges.challenge_04_disproof
