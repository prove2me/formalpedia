-- Prove2me | solution 1 for ExPostPrivacy.private_check
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:29:22.631865+00:00
-- url     : https://prove2.me/submissions/6f4baf35-5d1f-446f-83c4-ff10c4c1706f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_35.hex_bb.Thm_ExPostPrivacy_boundaries
import Theorems.hex_ed.hex_bf.Thm_ExPostPrivacy_above_threshold
import Definitions.hex_83.hex_ed.Def_ExPostPrivacy_Test

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

open ExPostPrivacy


theorem solution {X : Type} {d : ℕ} (adj : X → X → Prop) (f : X → Vec d)
    (D γ β : ℝ) (hD : 0 < D) (hγ : 0 < γ) (hb : 0 < β) (hb' : β < 1)
    (hf : ∀ x x', adj x x' → square (f x - f x') ≤ D^2)
    (g : Schedule) (μ : Measure (Trace d)) (hm : BrownianPath g μ)
    (k : ℕ) (τ Δ : ℝ) (hΔ : 0 < Δ) (u : Vec d → X → ℝ)
    (hu : ∀ x, Measurable (fun y => u y x))
    (hs : ∀ y x x', adj x x' → |u y x - u y x'| ≤ Δ)
    (l : Schedule) (ν : Measure (Trace 1)) (hn : LaplacePath l ν)
    (hl : ∀ i, l.t i = 2*Δ / envelope D γ β (g.t i)) :
    Certified adj (testLaw k (fun x => shifted μ (f x)) u τ l ν)
      (fun y => 2 * envelope D γ β (g.t y.1)) β := by
  have hlog : 0 < Real.log (1/β) := Real.log_pos ((lt_div_iff₀ hb).mpr (by simpa))
  have hp := (boundaries adj f D γ β (1/2) (Real.log (1/β)) hD hγ hb hb'
    (by norm_num) hlog (by ring) hf g μ hm).1
  have hc := above_threshold adj (fun x => shifted μ (f x))
    (fun n => envelope D γ β (g.t n)) β hp k τ Δ hΔ u hu hs l ν hn
  have he : (fun y : ℕ × Bool × Trace d => envelope D γ β (g.t y.1) + 2*Δ/l.t y.1) =
      fun y => 2 * envelope D γ β (g.t y.1) := by
    funext y
    rw [hl, div_div_eq_mul_div, mul_div_cancel_left₀ _ (by positivity), two_mul]
  rw [he] at hc
  exact hc
