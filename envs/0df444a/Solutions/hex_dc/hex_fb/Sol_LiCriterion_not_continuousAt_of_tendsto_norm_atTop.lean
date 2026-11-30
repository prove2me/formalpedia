-- Prove2me | solution 1 for LiCriterion.not_continuousAt_of_tendsto_norm_atTop
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:07:01.150858+00:00
-- url     : https://prove2.me/submissions/a5babb0d-63c1-40a4-b353-090b265e3945

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.NhdsWithin
import Definitions.hex_db.hex_9e.Def_Lc_LiCriterion_LogDerivPole
import Theorems.hex_29.hex_63.Thm_LiCriterion_nhdsWithin_neBot_punctured

set_option autoImplicit false
open scoped Topology
open Filter
open LiCriterion
namespace LiCriterion
theorem _root_.solution (f : ℂ → ℂ) (z0 : ℂ)
    (h : Tendsto (fun z : ℂ => ‖f z‖) (𝓝[≠] z0) atTop) :
    ¬ ContinuousAt f z0 := by
  intro hcont
  -- boundedness from continuity
  have hb : ∃ M : ℝ, ∀ᶠ z in 𝓝[≠] z0, ‖f z‖ ≤ M := by
    have hε : ∀ᶠ z in 𝓝 z0, ‖f z - f z0‖ < (1 : ℝ) := by
      have : ∀ᶠ z in 𝓝 z0, dist (f z) (f z0) < (1 : ℝ) := by
        simpa [Metric.tendsto_nhds] using
          (hcont.tendsto.eventually (Metric.ball_mem_nhds (f z0) (by norm_num)))
      simpa [dist_eq_norm] using this
    refine ⟨‖f z0‖ + 1, ?_⟩
    have hε' : ∀ᶠ z in 𝓝[≠] z0, ‖f z - f z0‖ < (1 : ℝ) :=
      eventually_nhdsWithin_of_eventually_nhds hε
    filter_upwards [hε'] with z hz
    have hz' : f z = (f z - f z0) + f z0 := by abel
    have htri : ‖f z‖ ≤ ‖f z0‖ + ‖f z - f z0‖ := by
      have hnorm : ‖f z‖ = ‖(f z - f z0) + f z0‖ := congrArg (fun w : ℂ => ‖w‖) hz'
      calc
        ‖f z‖ = ‖(f z - f z0) + f z0‖ := hnorm
        _ ≤ ‖f z - f z0‖ + ‖f z0‖ := norm_add_le _ _
        _ = ‖f z0‖ + ‖f z - f z0‖ := by ac_rfl
    have : ‖f z - f z0‖ ≤ 1 := le_of_lt hz
    linarith
  rcases hb with ⟨M, hM⟩
  have hlarge : ∀ᶠ z in 𝓝[≠] z0, M + 1 ≤ ‖f z‖ := (tendsto_atTop.1 h) (M + 1)
  have hfalse : ∀ᶠ z in 𝓝[≠] z0, False := by
    filter_upwards [hM, hlarge] with z hzM hzlarge
    have : M + 1 ≤ M := le_trans hzlarge hzM
    linarith
  have : (𝓝[≠] z0) = ⊥ := (eventually_false_iff_eq_bot).1 hfalse
  exact (nhdsWithin_neBot_punctured z0).ne this
end LiCriterion
