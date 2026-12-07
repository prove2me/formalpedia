-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.a3_3_cumulant_continuous_in_param
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T10:39:40.55407+00:00
-- url     : https://prove2.me/submissions/5ebbf2a3-dbd3-40f0-9834-8cf38fd77b1e

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_f7.hex_ed.Thm_Kyprianou_Ch10_Draft_a3_0a_laplace_pos_le_one
import Theorems.hex_84.hex_76.Thm_Kyprianou_Ch10_Grey_actual_cumulant_concave
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

/-- A3-3: the extracted cumulant is continuous in `θ` on all of `Time`.
Interior `(0,∞)` via the concavity donor + `ConcaveOn.continuousOn_interior`;
at `θ = 0` via dominated convergence on the lintegral (bound `1`), using
`ConservativePopulation` for a.e. finiteness of the paths. The real-valued
cumulant is proved continuous first; `NNReal.tendsto_coe` lifts it to `Time`. -/
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (hB : HasBranching Y) (hM : HasPathMarkov Y)
    (hCd : HasCadlagPaths Y) (hC : ConservativePopulation Y)
    (hu : HasCumulant Y (fun t θ => Real.toNNReal (-Real.log (laplace Y 1 t θ).toReal)))
    (t : Time) :
    Continuous (fun θ : Time => Real.toNNReal (-Real.log (laplace Y 1 t θ).toReal)) := by
  have h0a := Draft.a3_0a_laplace_pos_le_one Y hB hM hCd hC
  -- `v θ := -log L(1,t,θ) ≥ 0`, so `toNNReal` is the identity on the value.
  have hv0 : ∀ θ : Time, 0 ≤ -Real.log (laplace Y 1 t θ).toReal := by
    intro θ
    have hpos : 0 < (laplace Y 1 t θ).toReal :=
      ENNReal.toReal_pos (h0a.1 1 t θ).1.ne'
        ((h0a.1 1 t θ).2.trans_lt ENNReal.one_lt_top).ne
    have hle : (laplace Y 1 t θ).toReal ≤ 1 := by
      have h := ENNReal.toReal_mono ENNReal.one_ne_top (h0a.1 1 t θ).2
      simpa using h
    exact neg_nonneg.mpr (Real.log_nonpos hpos.le hle)
  have hcoe : ∀ θ : Time,
      ((Real.toNNReal (-Real.log (laplace Y 1 t θ).toReal) : Time) : ℝ)
        = -Real.log (laplace Y 1 t θ).toReal :=
    fun θ => Real.coe_toNNReal _ (hv0 θ)
  -- The real-valued cumulant as a function `ℝ → ℝ`, concave on `Ici 0`.
  have hconc : ConcaveOn ℝ (Ici 0)
      (fun q : ℝ => -Real.log (laplace Y 1 t q.toNNReal).toReal) := by
    have h := Grey.actual_cumulant_concave Y
      (fun t θ => Real.toNNReal (-Real.log (laplace Y 1 t θ).toReal)) hu t
    refine h.congr (fun q _hq => ?_)
    exact Real.coe_toNNReal _ (hv0 q.toNNReal)
  have hFcont : ContinuousOn (fun q : ℝ => -Real.log (laplace Y 1 t q.toNNReal).toReal)
      (Ioi 0) := by
    have h := hconc.continuousOn_interior
    rwa [interior_Ici] at h
  -- Real-valued cumulant continuity, split at `θ = 0`.
  have hG : Continuous (fun θ : Time =>
      ((Real.toNNReal (-Real.log (laplace Y 1 t θ).toReal) : Time) : ℝ)) := by
    rw [continuous_iff_continuousAt]
    intro θ₀
    by_cases hθ : θ₀ = 0
    · -- At `θ = 0`: `L(1,t,θ) → 1` by dominated convergence, so `v → 0`.
      subst hθ
      have hL0 : laplace Y 1 t 0 = 1 := h0a.2 1 t
      have hG0val : ((Real.toNNReal (-Real.log (laplace Y 1 t 0).toReal) : Time) : ℝ)
          = 0 := by
        rw [hcoe 0, hL0]
        simp
      have hLap : Tendsto (fun θ : Time => laplace Y 1 t θ) (𝓝 0) (𝓝 1) := by
        haveI := Y.probability 1
        have hmeas : ∀ θ : Time, Measurable (fun ω => expNegMass θ (Y.process t ω)) := by
          intro θ
          have h : Measurable (expNegMass θ) := by
            unfold expNegMass
            exact Measurable.ite (measurableSet_singleton ⊤) measurable_const (by fun_prop)
          exact h.comp (Y.measurable_coordinate t)
        have hb : ∀ θ : Time, ∀ ω, expNegMass θ (Y.process t ω) ≤ 1 := by
          intro θ ω
          unfold expNegMass
          split
          · exact zero_le_one
          · rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal
              (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
                (mul_nonneg θ.coe_nonneg ENNReal.toReal_nonneg)))
        have hfin : ∫⁻ _ω, (1 : Mass) ∂Y.law 1 ≠ ⊤ := by simp
        have hlim : ∀ᵐ ω ∂Y.law 1,
            Tendsto (fun θ : Time => expNegMass θ (Y.process t ω)) (𝓝 0) (𝓝 1) := by
          have hae : ∀ᵐ ω ∂Y.law 1, Y.process t ω ≠ ⊤ := by
            have hset : MeasurableSet {ω | Y.process t ω ≠ ⊤} :=
              (Y.measurable_coordinate t (measurableSet_singleton ⊤)).compl
            exact (mem_ae_iff_prob_eq_one hset).mpr (hC 1 t)
          filter_upwards [hae] with ω hω
          have h1 : ∀ θ : Time, expNegMass θ (Y.process t ω)
              = ENNReal.ofReal (Real.exp (-((θ : ℝ) * (Y.process t ω).toReal))) := by
            intro θ
            unfold expNegMass
            rw [if_neg hω]
          have h2 : Tendsto (fun θ : Time =>
              ENNReal.ofReal (Real.exp (-((θ : ℝ) * (Y.process t ω).toReal))))
              (𝓝 0) (𝓝 1) := by
            have hθc : Tendsto (fun θ : Time => (θ : ℝ)) (𝓝 0) (𝓝 ((0 : Time) : ℝ)) :=
              NNReal.continuous_coe.tendsto 0
            have hmul : Tendsto (fun θ : Time => -((θ : ℝ) * (Y.process t ω).toReal))
                (𝓝 0) (𝓝 0) := by
              have h : Tendsto (fun θ : Time => (θ : ℝ) * (Y.process t ω).toReal)
                  (𝓝 0) (𝓝 (0 * (Y.process t ω).toReal)) :=
                hθc.mul tendsto_const_nhds
              simpa using h.neg
            have hexp : Tendsto (fun θ : Time =>
                Real.exp (-((θ : ℝ) * (Y.process t ω).toReal))) (𝓝 0) (𝓝 1) := by
              simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hmul
            have hof := (ENNReal.continuous_ofReal.tendsto 1).comp hexp
            simpa [Function.comp_def] using hof
          exact h2.congr' (Eventually.of_forall (fun θ => (h1 θ).symm))
        unfold laplace
        have hDCT := tendsto_lintegral_filter_of_dominated_convergence
          (μ := Y.law 1) (l := 𝓝 (0 : Time))
          (F := fun θ ω => expNegMass θ (Y.process t ω)) (f := fun _ => 1)
          (fun _ => (1 : Mass))
          (Eventually.of_forall hmeas)
          (Eventually.of_forall (fun θ => Eventually.of_forall (hb θ)))
          hfin hlim
        simpa using hDCT
      have hToReal : Tendsto (fun θ : Time => (laplace Y 1 t θ).toReal) (𝓝 0) (𝓝 1) := by
        have h := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hLap
        simpa [Function.comp_def] using h
      have hlog : Tendsto (fun θ : Time => Real.log (laplace Y 1 t θ).toReal)
          (𝓝 0) (𝓝 (Real.log 1)) :=
        (Real.continuousAt_log one_ne_zero).tendsto.comp hToReal
      have hneg : Tendsto (fun θ : Time => -Real.log (laplace Y 1 t θ).toReal)
          (𝓝 0) (𝓝 0) := by
        simpa using hlog.neg
      have hG0 : Tendsto (fun θ : Time =>
          ((Real.toNNReal (-Real.log (laplace Y 1 t θ).toReal) : Time) : ℝ))
          (𝓝 0) (𝓝 0) :=
        hneg.congr' (Eventually.of_forall (fun θ => (hcoe θ).symm))
      rw [← hG0val] at hG0
      exact hG0
    · -- At `θ₀ > 0`: transfer the interior continuity of `F` along `θ ↦ (θ:ℝ)`.
      have hθpos : 0 < θ₀ := lt_of_le_of_ne zero_le (Ne.symm hθ)
      have hpos : (0 : ℝ) < (θ₀ : ℝ) := by exact_mod_cast hθpos
      have hmem : Ioi (0 : ℝ) ∈ 𝓝 (θ₀ : ℝ) := Ioi_mem_nhds hpos
      have hcomp : Tendsto
          ((fun q : ℝ => -Real.log (laplace Y 1 t q.toNNReal).toReal) ∘
            (fun θ : Time => (θ : ℝ))) (𝓝 θ₀)
          (𝓝 (-Real.log (laplace Y 1 t (θ₀ : ℝ).toNNReal).toReal)) :=
        (hFcont.continuousAt hmem).tendsto.comp (NNReal.continuous_coe.tendsto θ₀)
      rw [Real.toNNReal_coe] at hcomp
      have hGθ : Tendsto (fun θ : Time =>
          ((Real.toNNReal (-Real.log (laplace Y 1 t θ).toReal) : Time) : ℝ))
          (𝓝 θ₀) (𝓝 (-Real.log (laplace Y 1 t θ₀).toReal)) := by
        refine hcomp.congr' ?_
        filter_upwards with θ
        show -Real.log (laplace Y 1 t (θ : ℝ).toNNReal).toReal
          = ((Real.toNNReal (-Real.log (laplace Y 1 t θ).toReal) : Time) : ℝ)
        rw [Real.toNNReal_coe, Real.coe_toNNReal _ (hv0 θ)]
      rw [← hcoe θ₀] at hGθ
      exact hGθ
  -- Lift the real-valued continuity to `Time` via the coercion embedding.
  rw [continuous_iff_continuousAt]
  intro θ₀
  exact (NNReal.tendsto_coe).mp hG.continuousAt
