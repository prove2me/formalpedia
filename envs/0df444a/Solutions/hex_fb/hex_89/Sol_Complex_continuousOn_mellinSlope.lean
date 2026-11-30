-- Prove2me | solution 1 for Complex.continuousOn_mellinSlope
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:35:50.464423+00:00
-- url     : https://prove2.me/submissions/12f8ec29-b0c2-49dc-9cb2-970e9e64fbfc

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.AffineSpace.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Definitions.hex_43.hex_cd.Def_Pochhammer_IncompleteMellin

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory Set Filter intervalIntegral
open scoped Topology
public section
noncomputable section
open Complex
namespace Complex
theorem _root_.solution {a : ℝ} (ha : 0 < a) {K : ℝ → ℂ}
    (hK : ContDiffOn ℝ 1 K (Icc 0 a)) :
    ContinuousOn (mellinSlope a K) (Icc 0 a) := by
  have h0 : (0 : ℝ) ∈ Icc 0 a := left_mem_Icc.2 ha.le
  have hdiff : DifferentiableWithinAt ℝ K (Icc 0 a) 0 :=
    hK.differentiableOn (by norm_num) 0 h0
  have hhas : HasDerivWithinAt K (derivWithin K (Icc 0 a) 0) (Icc 0 a) 0 :=
    hdiff.hasDerivWithinAt
  intro t ht
  by_cases ht0 : t = 0
  · subst t
    have hlim : Tendsto (slope K 0) (nhdsWithin 0 (Icc 0 a \ {0}))
        (nhds (derivWithin K (Icc 0 a) 0)) :=
      hasDerivWithinAt_iff_tendsto_slope.mp hhas
    have hlim' : Tendsto (mellinSlope a K) (nhdsWithin 0 (Icc 0 a \ {0}))
        (nhds (mellinSlope a K 0)) := by
      simp only [mellinSlope, ↓reduceIte]
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : x ≠ 0 := hx.2
      simp [mellinSlope, hx0]
    have hC : ContinuousWithinAt (mellinSlope a K) (Icc 0 a \ {0}) 0 := hlim'
    have hinsert : insert (0 : ℝ) (Icc 0 a \ {0}) = Icc 0 a := by
      rw [insert_sdiff_singleton]
      exact insert_eq_of_mem h0
    rw [← hinsert]
    exact continuousWithinAt_insert_self.2 hC
  · have hne : t ≠ 0 := ht0
    have hK' : ContinuousOn K (Icc 0 a) := hK.continuousOn
    have hEq : EqOn (mellinSlope a K) (slope K 0) (Icc 0 a \ {0}) := by
      intro x hx
      have hx0 : x ≠ 0 := hx.2
      simp [mellinSlope, hx0]
    have hcont : ContinuousOn (slope K 0) (Icc 0 a \ {0}) := by
      have hden : ContinuousOn (fun y : ℝ => (y : ℂ)⁻¹) (Icc 0 a \ {0}) :=
        Complex.continuous_ofReal.continuousOn.inv₀ fun y hy => ofReal_ne_zero.mpr hy.2
      have hnum : ContinuousOn (fun y : ℝ => K y - K 0) (Icc 0 a \ {0}) :=
        (hK'.mono (sdiff_subset (t := ({0} : Set ℝ)))).sub continuousOn_const
      intro x hx
      have := (hden.mul hnum).continuousWithinAt hx
      refine this.congr ?_ ?_
      · intro y hy
        simp [slope_def_module, sub_zero, ← ofReal_inv]
      · simp [slope_def_module, sub_zero, ← ofReal_inv]
    have hC : ContinuousWithinAt (mellinSlope a K) (Icc 0 a \ {0}) t :=
      ((hcont.congr hEq).continuousWithinAt ⟨ht, hne⟩)
    have hnhds : 𝓝[Icc (0 : ℝ) a \ {0}] t = 𝓝[Icc 0 a] t := by
      have : ({0} : Set ℝ)ᶜ ∈ 𝓝[Icc 0 a] t :=
        mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hne)
      rw [sdiff_eq, inter_comm]
      exact nhdsWithin_inter_of_mem this
    change Tendsto (mellinSlope a K) (𝓝[Icc 0 a] t) _
    rw [← hnhds]
    exact hC
end Complex
