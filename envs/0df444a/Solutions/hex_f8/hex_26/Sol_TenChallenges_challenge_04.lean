-- Prove2me | solution 1 for TenChallenges.challenge_04
-- status  : ACCEPTED   (disprove)
-- author  : @Max Petersen
-- created : 2026-12-09T23:03:49.568809+00:00
-- url     : https://prove2.me/submissions/fb6b6e9f-460b-4cd2-a40f-c489d4c1eea6

/- Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license. -/
import Theorems.hex_0f.hex_7f.Thm_TenChallenges_challenge_04_disproof

open SimpleGraph

theorem solution : ¬ (∀ {W V : Type} [Fintype W] [Fintype V] [Nonempty V]
    (H : SimpleGraph W) (G : SimpleGraph V),
    (∃ X Y : Set W, H.IsBipartiteWith X Y ∧ X ∪ Y = Set.univ) → SidorenkoFor H G) :=
  TenChallenges.challenge_04_disproof
