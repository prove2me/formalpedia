-- Prove2me | solution 1 for ImpulseGames.Verification.step1_deviation_bound_player_two
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:22:18.245131+00:00
-- url     : https://prove2.me/submissions/b1e7c660-bfb7-4fd9-993f-c66f4691c094

import Mathlib
import Definitions.hex_97.hex_7f.Def_ImpulseGames_Verification_Game
import Definitions.hex_03.hex_d8.Def_ImpulseGames_Verification_QVI
import Theorems.hex_38.hex_d5.Thm_ImpulseGames_Verification_step_generic_le

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open ImpulseGames.Verification

theorem solution {d k : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) (𝔽 : Filtration ℝ≥0 m) (W : ℝ≥0 → Ω → (Fin k → ℝ))
    (hW : IsBrownianBasis P 𝔽 W) (G : Game d k) (hG : G.Standing)
    (V : Player → State d → ℝ) (δ : (i : Player) → State d → G.Imp i)
    (hV : VerificationHypotheses G V δ) (x : State d) (hx : x ∈ G.S)
    (C2 : Set (State d)) (ξ2 : State d → G.Imp .two) (Y : ℕ → ℝ≥0 → Ω → State d)
    (hY : IsAdmissible P 𝔽 W G x ((starProfile G V δ).update .two C2 ξ2) Y) :
    payoff P G x ((starProfile G V δ).update .two C2 ξ2) Y .two ≤ V .two x := by
  exact step_generic_le P 𝔽 W hW G hG V δ hV x hx .two _
    (by simp [Profile.update, starProfile, Player.other])
    (by simp [Profile.update, starProfile, Player.other]) Y hY
