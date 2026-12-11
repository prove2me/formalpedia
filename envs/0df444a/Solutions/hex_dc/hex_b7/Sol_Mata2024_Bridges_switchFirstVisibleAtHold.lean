-- Prove2me | solution 1 for Mata2024.Bridges.switchFirstVisibleAtHold
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T21:10:19.391245+00:00
-- url     : https://prove2.me/submissions/dc6f7d48-de27-425c-83b7-0441cdb0b329

import Theorems.hex_ab.hex_3b.Thm_Mata2024_Bridges_switchEpochBracket
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i : E) :
    ∀ᵐ ω ∂S.Pmap i,
      let T := S.hold 0 ω
      S.H T ω = S.state 1 ω ∧
        S.X T ω = S.driver (0,i) ω T+S.mark (0,i,S.state 1 ω) ω := by
  filter_upwards [hS.2.2.2.2.2.2.1 i,hS.2.2.2.2.2.2.2.2.1 i,
    Mata2024.Bridges.switchEpochBracket S hS i] with ω ho hc hB
  dsimp only
  let T := S.hold 0 ω
  have he : epoch S 1 ω = T := by simp [epoch,T]
  have hi : segmentIndex S T ω = 1 :=
    (hB.2.2.2.2 T 1).mpr ⟨he.le,he ▸ hB.1 (by norm_num)⟩
  refine ⟨by rw [(ho.2.2.2 T).1,hi],?_⟩
  rw [(ho.2.2.2 T).2]
  unfold concatenated
  rw [hi]
  dsimp only
  rw [he,tsub_self,(hc 1 (S.state 1 ω)).1,add_zero]
  simp [ho.1,T]
