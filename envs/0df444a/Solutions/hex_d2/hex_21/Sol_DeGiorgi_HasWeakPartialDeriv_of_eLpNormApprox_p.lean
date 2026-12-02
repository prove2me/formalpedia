-- Prove2me | solution 1 for DeGiorgi.HasWeakPartialDeriv.of_eLpNormApprox_p
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:36:24.159588+00:00
-- url     : https://prove2.me/submissions/1aeafa39-3771-46b2-ae9a-d1397a609764

import Definitions.hex_11.hex_84.Def_DeGiorgi_Foundations
import Definitions.hex_b7.hex_19.Def_DeGiorgi_WholeSpaceSobolev
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Definitions.hex_0e.hex_8c.Def_DeGiorgi_SobolevSpace_WeakDerivatives
section
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal Convolution Pointwise
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d] in
private lemma tendsto_integral_mul_of_eLpNorm_tendsto_zero_p
    {μ : Measure E} {f : E → ℝ} {g : ℕ → E → ℝ} {p q : ℝ}
    (hpq : p⁻¹ + q⁻¹ = 1) (hp : 1 < p) (hq : 1 < q)
    (hf : MemLp f (ENNReal.ofReal q) μ)
    (hg : ∀ n, MemLp (g n) (ENNReal.ofReal p) μ)
    (hlim : Tendsto (fun n => eLpNorm (g n) (ENNReal.ofReal p) μ) atTop (nhds 0)) :
    Tendsto (fun n => ∫ x, f x * g n x ∂μ) atTop (nhds 0) := by
  have hpqR : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp, hpq⟩
  let C : ℝ := MeasureTheory.lpNorm f (ENNReal.ofReal q) μ
  have hlim' : Tendsto (fun n => MeasureTheory.lpNorm (g n) (ENNReal.ofReal p) μ) atTop (nhds 0) := by
    have hlim_toReal :
        Tendsto (fun n => (eLpNorm (g n) (ENNReal.ofReal p) μ).toReal) atTop (nhds 0) :=
      (ENNReal.tendsto_toReal_zero_iff (fun n => (hg n).eLpNorm_ne_top)).2 hlim
    have hEq :
        (fun n => (eLpNorm (g n) (ENNReal.ofReal p) μ).toReal) =
          (fun n => MeasureTheory.lpNorm (g n) (ENNReal.ofReal p) μ) := by
      funext n
      simpa using
        (MeasureTheory.toReal_eLpNorm
          (μ := μ) (p := ENNReal.ofReal p) (f := g n) (hg n).aestronglyMeasurable)
    simpa [hEq] using hlim_toReal
  have hbound :
      ∀ n, |∫ x, f x * g n x ∂μ| ≤ C * MeasureTheory.lpNorm (g n) (ENNReal.ofReal p) μ := by
    intro n
    have h_int :
        |∫ x, f x * g n x ∂μ| ≤ ∫ x, ‖f x‖ * ‖g n x‖ ∂μ := by
      calc
        |∫ x, f x * g n x ∂μ| = ‖∫ x, f x * g n x ∂μ‖ := by rw [Real.norm_eq_abs]
        _ ≤ ∫ x, ‖f x * g n x‖ ∂μ := by
          simpa using norm_integral_le_integral_norm (μ := μ) (f := fun x => f x * g n x)
        _ = ∫ x, ‖f x‖ * ‖g n x‖ ∂μ := by simp_rw [norm_mul]
    have h_holder :=
      MeasureTheory.integral_mul_norm_le_Lp_mul_Lq
        (μ := μ) (f := f) (g := g n) (p := q) (q := p) hpqR.symm hf (hg n)
    have hp0 : ENNReal.ofReal p ≠ 0 := by
      intro hp0'
      have : p ≤ 0 := by simpa [ENNReal.ofReal_eq_zero] using hp0'
      linarith
    have hq0 : ENNReal.ofReal q ≠ 0 := by
      intro hq0'
      have : q ≤ 0 := by simpa [ENNReal.ofReal_eq_zero] using hq0'
      linarith
    have h_f_lp :
        MeasureTheory.lpNorm f (ENNReal.ofReal q) μ =
          (∫ x, ‖f x‖ ^ q ∂μ) ^ q⁻¹ := by
      simpa [ENNReal.toReal_ofReal (by linarith : 0 ≤ q)] using
        (MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal
          (μ := μ) (p := ENNReal.ofReal q) (f := f) hq0 (by simp) hf.aestronglyMeasurable)
    have h_g_lp :
        MeasureTheory.lpNorm (g n) (ENNReal.ofReal p) μ =
          (∫ x, ‖g n x‖ ^ p ∂μ) ^ p⁻¹ := by
      simpa [ENNReal.toReal_ofReal (by linarith : 0 ≤ p)] using
        (MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal
          (μ := μ) (p := ENNReal.ofReal p) (f := g n) hp0 (by simp) (hg n).aestronglyMeasurable)
    calc
      |∫ x, f x * g n x ∂μ| ≤ ∫ x, ‖f x‖ * ‖g n x‖ ∂μ := h_int
      _ ≤ C * MeasureTheory.lpNorm (g n) (ENNReal.ofReal p) μ := by
        simpa [C, h_f_lp, h_g_lp, mul_comm, mul_left_comm, mul_assoc] using h_holder
  have h_upper :
      Tendsto (fun n => C * MeasureTheory.lpNorm (g n) (ENNReal.ofReal p) μ) atTop (nhds 0) := by
    simpa using Tendsto.const_mul C hlim'
  have h_abs :
      Tendsto (fun n => |∫ x, f x * g n x ∂μ|) atTop (nhds 0) :=
    squeeze_zero (fun n => abs_nonneg _) hbound h_upper
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 h_abs
end DeGiorgi
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal Convolution Pointwise
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]
namespace DeGiorgi
namespace HasWeakPartialDeriv
theorem _root_.solution
    {Ω : Set E} (hΩ : IsOpen Ω)
    {p : ℝ} (hp : 1 < p)
    {i : Fin d} {f g : E → ℝ} {ψ : ℕ → E → ℝ} {gψ : ℕ → E → ℝ}
    (hf_memLp : MemLp f (ENNReal.ofReal p) (volume.restrict Ω))
    (hg_memLp : MemLp g (ENNReal.ofReal p) (volume.restrict Ω))
    (hψ_wd : ∀ n, HasWeakPartialDeriv i (gψ n) (ψ n) Ω)
    (hψ_fun_memLp : ∀ n, MemLp (fun x => ψ n x - f x) (ENNReal.ofReal p) (volume.restrict Ω))
    (hψ_fun :
      Tendsto (fun n => eLpNorm (fun x => ψ n x - f x) (ENNReal.ofReal p) (volume.restrict Ω))
        atTop (nhds 0))
    (hψ_grad_memLp : ∀ n, MemLp (fun x => gψ n x - g x) (ENNReal.ofReal p) (volume.restrict Ω))
    (hψ_grad :
      Tendsto (fun n => eLpNorm (fun x => gψ n x - g x) (ENNReal.ofReal p) (volume.restrict Ω))
        atTop (nhds 0)) :
    HasWeakPartialDeriv i g f Ω := by
  let _ := hΩ
  intro φ hφ hφ_supp hφ_sub
  let μ : Measure E := volume.restrict Ω
  let dφ : E → ℝ := fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)
  let q : ℝ := Real.conjExponent p
  have hpqR : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hpq : p⁻¹ + q⁻¹ = 1 := (Real.holderConjugate_iff.mp hpqR).2
  have hq : 1 < q := (Real.holderConjugate_iff.mp hpqR.symm).1
  letI : (ENNReal.ofReal p).HolderTriple (ENNReal.ofReal q) 1 :=
    ENNReal.HolderConjugate.of_toReal <| by
      simpa [ENNReal.toReal_ofReal (by linarith : 0 ≤ p),
        ENNReal.toReal_ofReal (by linarith : 0 ≤ q)] using hpqR
  have hdφ_memLp : MemLp dφ (ENNReal.ofReal q) μ := by
    have hcont : Continuous dφ := by
      simpa [dφ] using
        ((hφ.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply
          continuous_const)
    have hcpt : HasCompactSupport dφ := by
      simpa [dφ] using hφ_supp.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
    exact (hcont.memLp_of_hasCompactSupport hcpt).restrict _
  have hφ_memLp : MemLp φ (ENNReal.ofReal q) μ :=
    (hφ.continuous.memLp_of_hasCompactSupport hφ_supp).restrict _
  have h_fun_int :
      Tendsto (fun n => ∫ x, dφ x * (ψ n x - f x) ∂μ) atTop (nhds 0) :=
    tendsto_integral_mul_of_eLpNorm_tendsto_zero_p hpq hp hq hdφ_memLp hψ_fun_memLp hψ_fun
  have h_grad_int :
      Tendsto (fun n => ∫ x, φ x * (gψ n x - g x) ∂μ) atTop (nhds 0) :=
    tendsto_integral_mul_of_eLpNorm_tendsto_zero_p hpq hp hq hφ_memLp hψ_grad_memLp hψ_grad
  have h_lhs_tendsto :
      Tendsto (fun n => ∫ x in Ω, ψ n x * dφ x)
        atTop (nhds (∫ x in Ω, f x * dφ x)) := by
    have h_eq :
        (fun n => ∫ x in Ω, ψ n x * dφ x) =
          fun n => (∫ x in Ω, f x * dφ x) + ∫ x, dφ x * (ψ n x - f x) ∂μ := by
      funext n
      have hfi : Integrable (fun x => f x * dφ x) μ :=
        (hdφ_memLp.integrable_mul hf_memLp).congr (Filter.Eventually.of_forall fun x => mul_comm (dφ x) (f x))
      have hdi : Integrable (fun x => dφ x * (ψ n x - f x)) μ :=
        hdφ_memLp.integrable_mul (hψ_fun_memLp n)
      calc
        ∫ x in Ω, ψ n x * dφ x
            = ∫ x, (f x * dφ x) + dφ x * (ψ n x - f x) ∂μ := by
                congr with x
                ring
        _ = (∫ x, f x * dφ x ∂μ) + ∫ x, dφ x * (ψ n x - f x) ∂μ :=
              integral_add hfi hdi
    rw [h_eq]
    simpa [μ] using Tendsto.const_add _ h_fun_int
  have h_rhs_tendsto :
      Tendsto (fun n => -∫ x in Ω, gψ n x * φ x)
        atTop (nhds (-∫ x in Ω, g x * φ x)) := by
    have h_eq :
        (fun n => -∫ x in Ω, gψ n x * φ x) =
          fun n => -(∫ x in Ω, g x * φ x) - ∫ x, φ x * (gψ n x - g x) ∂μ := by
      funext n
      have hgi : Integrable (fun x => g x * φ x) μ :=
        (hφ_memLp.integrable_mul hg_memLp).congr (Filter.Eventually.of_forall fun x => mul_comm (φ x) (g x))
      have hdi : Integrable (fun x => φ x * (gψ n x - g x)) μ :=
        hφ_memLp.integrable_mul (hψ_grad_memLp n)
      have : ∫ x, gψ n x * φ x ∂μ =
          (∫ x, g x * φ x ∂μ) + ∫ x, φ x * (gψ n x - g x) ∂μ := by
        calc
          ∫ x, gψ n x * φ x ∂μ
              = ∫ x, (g x * φ x) + φ x * (gψ n x - g x) ∂μ := by
                  congr with x
                  ring
          _ = (∫ x, g x * φ x ∂μ) + ∫ x, φ x * (gψ n x - g x) ∂μ :=
                integral_add hgi hdi
      linarith
    have h_aux :
        Tendsto
          (fun n => -(∫ x, g x * φ x ∂μ) - ∫ x, φ x * (gψ n x - g x) ∂μ)
          atTop (nhds (-(∫ x, g x * φ x ∂μ) - 0)) :=
      Tendsto.const_sub _ h_grad_int
    simpa [μ, h_eq] using h_aux
  have h_eq_n :
      ∀ n,
        ∫ x in Ω, ψ n x * dφ x = -∫ x in Ω, gψ n x * φ x := by
    intro n
    exact hψ_wd n φ hφ hφ_supp hφ_sub
  have h_eq_tendsto :
      Tendsto (fun n => ∫ x in Ω, ψ n x * dφ x)
        atTop (nhds (-∫ x in Ω, g x * φ x)) := by
    simpa [h_eq_n] using h_rhs_tendsto
  exact tendsto_nhds_unique h_lhs_tendsto h_eq_tendsto
end HasWeakPartialDeriv
end DeGiorgi
