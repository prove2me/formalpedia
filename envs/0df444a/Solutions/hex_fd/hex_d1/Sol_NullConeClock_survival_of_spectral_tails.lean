-- Prove2me | solution 1 for NullConeClock.survival_of_spectral_tails
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T21:57:42.928809+00:00
-- url     : https://prove2.me/submissions/6a279492-a4fc-4f0b-93bb-8a3e58285ff8

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Theorems.hex_f6.hex_dd.Thm_NullConeClock_spectral_tail_error

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

theorem solution {H κ : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {F : Filter κ} [F.NeBot] {Y : κ → Type*} [∀ k, MeasurableSpace (Y k)]
    (μk : ∀ k, Measure (Y k)) (u : ∀ k, Y k → ℝ)
    (hu : ∀ k, Measurable (u k)) (hu0 : ∀ k x, 0 ≤ u k x)
    (T : ∀ k, H →ₗᵢ[ℂ] Lp ℂ 2 (μk k))
    (Ω projected : H) (ψ : ℝ → H) (cut : ℝ → κ → H)
    (unit : ‖Ω‖ = 1)
    (damped : ∀ L, 0 < L → ∀ k, ∀ᵐ x ∂μk k,
      T k (cut L k) x = ((L / (L + u k x) : ℝ) : ℂ) * T k Ω x)
    (first : ∀ L, 0 < L → Tendsto (cut L) F (𝓝 (ψ L)))
    (second : Tendsto ψ atTop (𝓝 projected))
    (tight : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧
      ∀ᶠ k in F, (∫ x in {x | M < u k x}, ‖T k Ω x‖ ^ 2 ∂μk k) ≤ ε) :
    projected = Ω := by
  have small (ε : ℝ) (hε : 0 < ε) : ‖projected - Ω‖ ^ 2 ≤ ε := by
    obtain ⟨M, hM, tail⟩ := tight ε hε
    have per (L : ℝ) (hL : 0 < L) : ‖ψ L - Ω‖ ^ 2 ≤ M / L + ε := by
      apply le_of_tendsto (((first L hL).sub (tendsto_const_nhds (x := Ω))).norm.pow 2)
      filter_upwards [tail] with k hk
      have bound := NullConeClock.spectral_tail_error (hu k) (hu0 k) hL hM (T k Ω) (T k (cut L k))
        (((T k).norm_map Ω).trans unit) (damped L hL k)
      rw [← (T k).map_sub, (T k).norm_map] at bound
      exact bound.trans (add_le_add le_rfl hk)
    have limit : Tendsto (fun L : ℝ => M / L + ε) atTop (𝓝 ε) := by
      simpa using (tendsto_id.const_div_atTop M).add (tendsto_const_nhds (x := ε))
    exact le_of_tendsto_of_tendsto ((second.sub (tendsto_const_nhds (x := Ω))).norm.pow 2) limit
      ((eventually_gt_atTop (0 : ℝ)).mono fun L hL => per L hL)
  by_contra h
  have hd : 0 < ‖projected - Ω‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h))
  linarith [small (‖projected - Ω‖ ^ 2 / 2) (half_pos hd)]
