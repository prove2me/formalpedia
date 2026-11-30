-- Prove2me | solution 1 for LiCriterion.tendsto_norm_logDeriv_of_analyticAt_of_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:04:43.567825+00:00
-- url     : https://prove2.me/submissions/d1ec7050-53ad-44b0-ae97-5cbc9b8b4518

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.NhdsWithin
import Definitions.hex_db.hex_9e.Def_Lc_LiCriterion_LogDerivPole
import Theorems.hex_81.hex_17.Thm_LiCriterion_logDeriv_congr_of_eventuallyEq
import Theorems.hex_84.hex_95.Thm_LiCriterion_tendsto_norm_add_div_atTop

set_option autoImplicit false
open scoped Topology
open Filter
open LiCriterion
namespace LiCriterion
theorem _root_.solution {f : ℂ → ℂ} {z0 : ℂ}
    (hf : AnalyticAt ℂ f z0) (hf0 : f z0 = 0) (hne : ¬ (∀ᶠ z in 𝓝 z0, f z = 0)) :
    Tendsto (fun z => ‖_root_.logDeriv f z‖) (𝓝[≠] z0) atTop := by
  classical
  rcases (AnalyticAt.exists_eventuallyEq_pow_smul_nonzero_iff (f := f) (z₀ := z0) hf).2 hne with
    ⟨n, g, hg_an, hg0_ne, hfg⟩
  have hfg_mul : ∀ᶠ z in 𝓝 z0, f z = (z - z0) ^ n * g z := by
    filter_upwards [hfg] with z hz
    simpa using hz
  have hnpos : 0 < n := by
    by_contra hn
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    have hfg_eq : f =ᶠ[𝓝 z0] g := by
      have : ∀ᶠ z in 𝓝 z0, f z = g z := by
        filter_upwards [hfg_mul] with z hz
        simpa [hn0] using hz
      exact this
    have : f z0 = g z0 := Filter.EventuallyEq.eq_of_nhds hfg_eq
    exact hg0_ne (by simpa [hf0] using this.symm)
  have hmem : {z : ℂ | f z = (z - z0) ^ n * g z} ∈ 𝓝 z0 := hfg_mul
  rcases mem_nhds_iff.1 hmem with ⟨V, hVsub, hVopen, hz0V⟩
  have hVnhds : V ∈ 𝓝 z0 := hVopen.mem_nhds hz0V
  have hVevent : ∀ᶠ z in 𝓝[≠] z0, z ∈ V :=
    eventually_nhdsWithin_of_eventually_nhds (by simpa using hVnhds)
  have hne' : ∀ᶠ z in 𝓝[≠] z0, z ≠ z0 :=
    (self_mem_nhdsWithin : {z : ℂ | z ≠ z0} ∈ 𝓝[{z : ℂ | z ≠ z0}] z0)
  have hpow_ne : ∀ᶠ z in 𝓝[≠] z0, (z - z0) ^ n ≠ 0 := by
    filter_upwards [hne'] with z hz
    exact pow_ne_zero n (sub_ne_zero.mpr hz)
  have hgne : ∀ᶠ z in 𝓝[≠] z0, g z ≠ 0 := by
    have : ∀ᶠ z in 𝓝 z0, g z ≠ 0 := hg_an.continuousAt.eventually_ne hg0_ne
    exact eventually_nhdsWithin_of_eventually_nhds this
  have hgdiff : ∀ᶠ z in 𝓝[≠] z0, DifferentiableAt ℂ g z := by
    have : ∀ᶠ z in 𝓝 z0, DifferentiableAt ℂ g z :=
      (hg_an.eventually_analyticAt).mono (fun z hz => hz.differentiableAt)
    exact eventually_nhdsWithin_of_eventually_nhds this
  have hglog_an : AnalyticAt ℂ (_root_.logDeriv g) z0 := by
    have hgder : AnalyticAt ℂ (deriv g) z0 := hg_an.deriv
    simpa [_root_.logDeriv] using hgder.div hg_an hg0_ne
  have hglog_bdd : ∃ M, ∀ᶠ z in 𝓝[≠] z0, ‖(_root_.logDeriv g) z‖ ≤ M := by
    have hcont : ContinuousAt (_root_.logDeriv g) z0 := hglog_an.continuousAt
    have hε : ∀ᶠ z in 𝓝 z0, ‖(_root_.logDeriv g) z - (_root_.logDeriv g) z0‖ < (1 : ℝ) := by
      have : ∀ᶠ z in 𝓝 z0,
          dist ((_root_.logDeriv g) z) ((_root_.logDeriv g) z0) < (1 : ℝ) := by
        simpa [Metric.tendsto_nhds] using
          (hcont.tendsto.eventually
            (Metric.ball_mem_nhds ((_root_.logDeriv g) z0) (by norm_num)))
      simpa [dist_eq_norm] using this
    refine ⟨‖(_root_.logDeriv g) z0‖ + 1, ?_⟩
    have hε' : ∀ᶠ z in 𝓝[≠] z0,
        ‖(_root_.logDeriv g) z - (_root_.logDeriv g) z0‖ < (1 : ℝ) :=
      eventually_nhdsWithin_of_eventually_nhds hε
    filter_upwards [hε'] with z hz
    have hz' :
        (_root_.logDeriv g) z =
          ((_root_.logDeriv g) z - (_root_.logDeriv g) z0) + (_root_.logDeriv g) z0 := by
      abel
    have htri :
        ‖(_root_.logDeriv g) z‖ ≤
          ‖(_root_.logDeriv g) z0‖ + ‖(_root_.logDeriv g) z - (_root_.logDeriv g) z0‖ := by
      have hnorm :
          ‖(_root_.logDeriv g) z‖ =
            ‖((_root_.logDeriv g) z - (_root_.logDeriv g) z0) + (_root_.logDeriv g) z0‖ := by
        exact congrArg (fun w : ℂ => ‖w‖) hz'
      calc
        ‖(_root_.logDeriv g) z‖ =
            ‖((_root_.logDeriv g) z - (_root_.logDeriv g) z0) + (_root_.logDeriv g) z0‖ := hnorm
        _ ≤ ‖(_root_.logDeriv g) z - (_root_.logDeriv g) z0‖ + ‖(_root_.logDeriv g) z0‖ :=
            norm_add_le _ _
        _ = ‖(_root_.logDeriv g) z0‖ + ‖(_root_.logDeriv g) z - (_root_.logDeriv g) z0‖ := by
            ac_rfl
    have : ‖(_root_.logDeriv g) z - (_root_.logDeriv g) z0‖ ≤ 1 := le_of_lt hz
    linarith
  have hlog_eq : ∀ᶠ z in 𝓝[≠] z0,
      _root_.logDeriv f z = (n : ℂ) / (z - z0) + _root_.logDeriv g z := by
    filter_upwards [hVevent, hpow_ne, hgne, hgdiff] with z hzV hzpow hzgn hzdiff
    have hEqOn : ∀ w ∈ V, f w = (w - z0) ^ n * g w := fun w hw => hVsub hw
    have hev : f =ᶠ[𝓝 z] (fun w => (w - z0) ^ n * g w) := by
      have hVnhds_z : V ∈ 𝓝 z := hVopen.mem_nhds hzV
      have : ∀ᶠ w in 𝓝 z, w ∈ V := by simpa using hVnhds_z
      refine this.mono ?_
      intro w hw
      exact hEqOn w hw
    have hlogcongr :
        _root_.logDeriv f z = _root_.logDeriv (fun w => (w - z0) ^ n * g w) z :=
      logDeriv_congr_of_eventuallyEq f (fun w => (w - z0) ^ n * g w) z hev
    have hdf : DifferentiableAt ℂ (fun w : ℂ => (w - z0) ^ n) z := by
      have hsub : DifferentiableAt ℂ (fun w : ℂ => w - z0) z := by
        exact differentiableAt_id.sub (differentiableAt_const (c := z0))
      have hpow : DifferentiableAt ℂ (fun x : ℂ => x ^ n) (z - z0) := by
        exact differentiableAt_pow (𝕜 := ℂ) (n := n) (x := z - z0)
      change DifferentiableAt ℂ (fun w : ℂ => ((fun x : ℂ => x ^ n) ((fun w : ℂ => w - z0) w))) z
      exact hpow.comp z hsub
    have hmul :
        _root_.logDeriv (fun w => (w - z0) ^ n * g w) z =
          _root_.logDeriv (fun w : ℂ => (w - z0) ^ n) z + _root_.logDeriv g z := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        (_root_.logDeriv_mul (f := fun w : ℂ => (w - z0) ^ n) (g := g) (x := z)
          hzpow hzgn hdf hzdiff)
    have hlin : _root_.logDeriv (fun w : ℂ => (w - z0) ^ n) z = (n : ℂ) / (z - z0) := by
      by_cases hn0 : n = 0
      · subst hn0
        simp [_root_.logDeriv]
      · have hdf' : DifferentiableAt ℂ (fun w : ℂ => w - z0) z := by
          exact differentiableAt_id.sub (differentiableAt_const (c := z0))
        have hpow' := _root_.logDeriv_fun_pow (f := fun w : ℂ => w - z0) (x := z) hdf' n
        have hld : _root_.logDeriv (fun w : ℂ => w - z0) z = (1 : ℂ) / (z - z0) := by
          simp [_root_.logDeriv]
        simpa [hld, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hpow'
    calc
      _root_.logDeriv f z
          = _root_.logDeriv (fun w => (w - z0) ^ n * g w) z := hlogcongr
      _ = _root_.logDeriv (fun w : ℂ => (w - z0) ^ n) z + _root_.logDeriv g z := hmul
      _ = (n : ℂ) / (z - z0) + _root_.logDeriv g z := by simp [hlin]
  have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hnpos)
  have hunb : Tendsto (fun z => ‖(n : ℂ) / (z - z0) + _root_.logDeriv g z‖) (𝓝[≠] z0) atTop :=
    tendsto_norm_add_div_atTop (n := (n : ℂ)) hn_ne z0 (_root_.logDeriv g) hglog_bdd
  exact hunb.congr' (hlog_eq.mono (fun z hz => by simp [hz]))
end LiCriterion
