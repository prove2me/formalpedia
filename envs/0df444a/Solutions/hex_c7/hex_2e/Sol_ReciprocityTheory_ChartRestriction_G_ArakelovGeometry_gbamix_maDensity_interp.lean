-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.gbamix_maDensity_interp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:22:15.420862+00:00
-- url     : https://prove2.me/submissions/cbfed8c3-8161-4519-9c0c-f22b5a6637c1

import Definitions.hex_53.hex_8b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AInterpSt
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_d5.hex_33.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_CasChainA
import Definitions.hex_63.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMixSt
import Theorems.hex_0e.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_det_interp
import Theorems.hex_b9.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_gaamix_cxHessian_comb
import Theorems.hex_b0.hex_af.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_gaamix_contDiffAt_log
import Theorems.hex_f4.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_gaamix_log_interp
import Theorems.hex_1e.hex_31.Thm_ReciprocityTheory_AnForm_A_mdisc_const
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.GeometryOfNumbersTheory MvPolynomial MeasureTheory Module Filter Asymptotics
open scoped ComplexOrder Topology ContDiff
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ] {D : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
theorem _root_.solution {m₀ m₁ : ConeMetric ℂ (Ix κ)} (h₀ : IsSmoothMetric m₀)
    (h₁ : IsSmoothMetric m₁) (t : ℝ) {γ : (Fin D → ℂ) → Ix κ → ℂ} {y : Fin D → ℂ}
    (hγ : ∀ᶠ y' in 𝓝 y, DifferentiableAt ℂ γ y' ∧ γ y' ≠ 0) :
    maDensity (fun j y' => purePot (interp m₀ m₁ t) D j (γ y')) y =
      ∑ i ∈ Finset.range (D + 1), (D.choose i : ℝ) * t ^ i * (1 - t) ^ (D - i) *
        maDensity (fun j y' => mixPot m₀ m₁ D i j (γ y')) y := by
  have hev : ∀ᶠ y' in 𝓝 y, ∀ᶠ y'' in 𝓝 y', DifferentiableAt ℂ γ y'' ∧ γ y'' ≠ 0 :=
    hγ.eventually_nhds
  have ha : ∀ᶠ y' in 𝓝 y, ContDiffAt ℝ 2 (fun y'' => Real.log (m₀.ρ (γ y''))) y' := by
    filter_upwards [hev] with y' hy'
    exact gaamix_contDiffAt_log h₀ (hy'.mono fun _ h => h.1) hy'.self_of_nhds.2
  have hb : ∀ᶠ y' in 𝓝 y, ContDiffAt ℝ 2 (fun y'' => Real.log (m₁.ρ (γ y''))) y' := by
    filter_upwards [hev] with y' hy'
    exact gaamix_contDiffAt_log h₁ (hy'.mono fun _ h => h.1) hy'.self_of_nhds.2
  have hψ : (fun y' => Real.log ((interp m₀ m₁ t).ρ (γ y'))) =ᶠ[𝓝 y]
      fun y' => (1 - t) * Real.log (m₀.ρ (γ y')) + t * Real.log (m₁.ρ (γ y')) := by
    filter_upwards [hγ] with y' hy'
    exact gaamix_log_interp m₀ m₁ t hy'.2
  have hH := gaamix_cxHessian_comb (1 - t) t ha hb hψ
  set H₀ := cxHessian (fun y'' => Real.log (m₀.ρ (γ y''))) y
  set H₁ := cxHessian (fun y'' => Real.log (m₁.ρ (γ y''))) y
  have hmix : ∀ i, (fun k => cxHessian (fun y' => mixPot m₀ m₁ D i k (γ y')) y) =
      fun j : Fin D => if j.val < i then H₁ else H₀ := by
    intro i
    funext k
    by_cases hk : k.val < i
    · simp only [mixPot, hk, if_true]; rfl
    · simp only [mixPot, hk, if_false]; rfl
  have hpure : (fun k => cxHessian (fun y' => purePot (interp m₀ m₁ t) D k (γ y')) y) =
      fun _ => (1 - (t : ℂ)) • H₀ + (t : ℂ) • H₁ := by
    funext k
    show cxHessian (fun y' => Real.log ((interp m₀ m₁ t).ρ (γ y'))) y = _
    rw [hH]
    push_cast
    rfl
  simp only [maDensity]
  have hc : mixedDisc (fun _ : Fin D => (1 - (t : ℂ)) • H₀ + (t : ℂ) • H₁) =
      ((1 - (t : ℂ)) • H₀ + (t : ℂ) • H₁).det := ReciprocityTheory.AnForm.A.mdisc_const _
  rw [hpure, hc, det_interp, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hmix i]
  have e : (D.choose i : ℂ) * (t : ℂ) ^ i * (1 - (t : ℂ)) ^ (D - i) =
      ((D.choose i * t ^ i * (1 - t) ^ (D - i) : ℝ) : ℂ) := by push_cast; ring
  rw [e, Complex.re_ofReal_mul]
  ring
end ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
