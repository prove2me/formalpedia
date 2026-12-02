-- Prove2me | solution 1 for UnitaryProducts.Paper.walk_constant_limit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:35:31.825227+00:00
-- url     : https://prove2.me/submissions/fe41582d-4aad-4d75-bb1b-30f1ecc95c0d

module
public import Definitions.hex_64.hex_3d.Def_UnitaryProducts_Comparison_SpectralWidth
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_67.hex_ba.Def_UnitaryProducts_Walks_LogarithmDerivativeBounds
public import Definitions.hex_5c.hex_91.Def_UnitaryProducts_Walks_SharpComparison
public import Theorems.hex_55.hex_1c.Thm_UnitaryProducts_Paper_frameBound_sub_div_eq_integral
public import Theorems.hex_24.hex_e2.Thm_UnitaryProducts_Paper_frameBound_eq_closed
public import Theorems.hex_f3.hex_dd.Thm_UnitaryProducts_Paper_frameLip_eq_closed
public import Theorems.hex_71.hex_03.Thm_UnitaryProducts_Corrector_one_div_twelve_le_frameBound
public import Theorems.hex_df.hex_ca.Thm_UnitaryProducts_Paper_frameBound_le_pole
public import Theorems.hex_d6.hex_4c.Thm_UnitaryProducts_Paper_paper_series_eq
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
public import Theorems.hex_c5.hex_7d.Thm_UnitaryProducts_walkLogSlope_closed
public import Theorems.hex_97.hex_72.Thm_UnitaryProducts_walkLogSlope_eq_sinBound
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self


section
@[expose] public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter UnitaryProducts.Corrector
noncomputable section
namespace UnitaryProducts.Paper
open UnitaryProducts
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
variable [NeZero d]
end UnitaryProducts.Paper
namespace UnitaryProducts.Paper
open UnitaryProducts
private theorem paper_mean_slope_eq {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) :
    ∫ t in (0:ℝ)..1, deriv (fun y : ℝ ↦ ∑' n : ℕ+, 2/(4*π^2*(n:ℝ)^2-y^2)) (t*w) =
      (frameBound w - 1/12)/w := by
  rw [frameBound_sub_div_eq_integral hw0 hw]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  exact (paper_series_eq (mul_nonneg ht.1 hw0)
    (lt_of_le_of_lt (mul_le_of_le_one_left hw0 ht.2) hw)).2
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
variable [NeZero d]
end UnitaryProducts.Paper
namespace UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.Dressed UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
private theorem tendsto_nhdsGT_of_continuousAt {f : ℝ → ℝ} {L : ℝ} (hf : ContinuousAt f 0)
    (h0 : f 0 = L) : Tendsto f (𝓝[>] 0) (𝓝 L) :=
  h0 ▸ hf.tendsto.mono_left nhdsWithin_le_nhds
private theorem walk_reflect {φ : ℝ} (hφ : φ ≠ 0) :
    Real.sin (φ/2) = φ/2*Real.sinc (φ/2) ∧
    Real.sin ((2*π-φ)/2) = Real.sin (φ/2) ∧
    Real.cos ((2*π-φ)/2) = -Real.cos (φ/2) ∧
    Real.sin ((2*π-φ)/2/2) = Real.cos (φ/4) := by
  have e1 : (2*π-φ)/2 = π-φ/2 := by ring
  have e2 : (2*π-φ)/2/2 = π/2-φ/4 := by ring
  refine ⟨?_, by rw [e1, Real.sin_pi_sub], by rw [e1, Real.cos_pi_sub],
    by rw [e2, Real.sin_pi_div_two_sub]⟩
  rw [Real.sinc_of_ne_zero (div_ne_zero hφ two_ne_zero)]
  field_simp
private theorem walk_asymptotics :
    Tendsto (fun φ ↦ φ*walkLogSlope (2*π-φ)) (𝓝[>] 0) (𝓝 (2*π)) ∧
    Tendsto (fun φ ↦ walkLogSlope ((2*π-φ)/2)) (𝓝[>] 0) (𝓝 (π/2)) ∧
    Tendsto (fun φ ↦ φ*frameBound (2*π-φ)) (𝓝[>] 0) (𝓝 (1/(2*π))) ∧
    Tendsto (fun φ ↦ φ^2*frameLip (2*π-φ)) (𝓝[>] 0) (𝓝 (1/(2*π))) := by
  have hpi := pi_pos
  have hev : ∀ᶠ φ in 𝓝[>] (0:ℝ), φ ∈ Ioo 0 π := Ioo_mem_nhdsGT hpi
  have hsinc : ContinuousAt (fun φ : ℝ ↦ Real.sinc (φ/2)) 0 :=
    (Real.continuous_sinc.comp (continuous_id.div_const 2)).continuousAt
  have hw : ContinuousAt (fun φ : ℝ ↦ 2*π-φ) 0 := continuousAt_const.sub continuousAt_id
  have hw0 : (2*π-0) ≠ 0 := by linarith
  have hc2 : ContinuousAt (fun φ : ℝ ↦ Real.cos (φ/2)) 0 :=
    (Real.continuous_cos.comp (continuous_id.div_const 2)).continuousAt
  have hc4 : ContinuousAt (fun φ : ℝ ↦ Real.cos (φ/4)) 0 :=
    (Real.continuous_cos.comp (continuous_id.div_const 4)).continuousAt
  have hs0 : Real.sinc ((0:ℝ)/2) ≠ 0 := by rw [zero_div, Real.sinc_zero]; norm_num
  -- At `0 < φ < π`: `sin(φ/2) > 0`, so `sinc(φ/2) ≠ 0`, and `w = 2π - φ ∈ (π, 2π)`.
  have hpos : ∀ φ ∈ Ioo 0 π, Real.sinc (φ/2) ≠ 0 ∧ 0 < 2*π-φ ∧ 2*π-φ < 2*π := by
    intro φ hφ
    obtain ⟨h1, -, -, -⟩ := walk_reflect hφ.1.ne'
    have hs : 0 < Real.sin (φ/2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.1])
      (by linarith [hφ.2])
    refine ⟨fun h ↦ ?_, by linarith [hφ.2], by linarith [hφ.1]⟩
    rw [h, mul_zero] at h1
    exact hs.ne' h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- φS(w) = (2π - φ)/sinc(φ/2).
    have hA : ContinuousAt (fun φ : ℝ ↦ (2*π-φ)/Real.sinc (φ/2)) 0 := hw.div hsinc hs0
    refine (tendsto_nhdsGT_of_continuousAt hA
      (by rw [zero_div, Real.sinc_zero]; ring)).congr' ?_
    filter_upwards [hev] with φ hφ
    obtain ⟨h1, h2, -, -⟩ := walk_reflect hφ.1.ne'
    obtain ⟨hsc, hwp, hw2⟩ := hpos φ hφ
    have hφ0 : φ ≠ 0 := hφ.1.ne'
    rw [walkLogSlope_eq_sinBound hwp hw2, sinBound, h2, h1]
    generalize Real.sinc (φ/2) = σ at hsc ⊢
    field_simp
  · -- κ = (π/2 - φ/4)/cos(φ/4).
    have hA : ContinuousAt (fun φ : ℝ ↦ (2*π-φ)/4/Real.cos (φ/4)) 0 :=
      (hw.div_const 4).div hc4 (by rw [zero_div, Real.cos_zero]; norm_num)
    refine (tendsto_nhdsGT_of_continuousAt hA (by rw [zero_div, Real.cos_zero]; ring)).congr' ?_
    filter_upwards [hev] with φ hφ
    obtain ⟨-, -, -, h4⟩ := walk_reflect hφ.1.ne'
    obtain ⟨-, hwp, hw2⟩ := hpos φ hφ
    rw [walkLogSlope_eq_sinBound (by linarith) (by linarith), sinBound, h4]
    ring
  · -- φ𝒩(w) = φ/w² + cos(φ/2)/(sinc(φ/2) w).
    have hA : ContinuousAt
        (fun φ : ℝ ↦ φ/(2*π-φ)^2+Real.cos (φ/2)/(Real.sinc (φ/2)*(2*π-φ))) 0 :=
      (continuousAt_id.div (hw.pow 2) (pow_ne_zero 2 hw0)).add
        (hc2.div (hsinc.mul hw) (mul_ne_zero hs0 hw0))
    have h0 : (0:ℝ)/(2*π-0)^2+Real.cos (0/2)/(Real.sinc (0/2)*(2*π-0)) = 1/(2*π) := by
      simp only [zero_div, Real.sinc_zero, Real.cos_zero, sub_zero, zero_add]; field_simp
    refine (tendsto_nhdsGT_of_continuousAt hA h0).congr' ?_
    filter_upwards [hev] with φ hφ
    obtain ⟨h1, h2, h3, -⟩ := walk_reflect hφ.1.ne'
    obtain ⟨hsc, hwp, hw2⟩ := hpos φ hφ
    have hφ0 : φ ≠ 0 := hφ.1.ne'
    rw [frameBound_eq_closed hwp hw2, Real.cot_eq_cos_div_sin, h2, h3, h1]
    generalize Real.sinc (φ/2) = σ at hsc ⊢
    generalize Real.cos (φ/2) = γ
    field_simp
    ring
  · -- φ²𝒩'(w) = -2φ²/w³ - φcos(φ/2)/(w² sinc(φ/2)) + 1/(w sinc(φ/2)²).
    have hA : ContinuousAt (fun φ : ℝ ↦ -2*φ^2/(2*π-φ)^3-
        φ*Real.cos (φ/2)/((2*π-φ)^2*Real.sinc (φ/2))+1/((2*π-φ)*Real.sinc (φ/2)^2)) 0 :=
      (((continuousAt_const.mul (continuousAt_id.pow 2)).div (hw.pow 3) (pow_ne_zero 3 hw0)).sub
        ((continuousAt_id.mul hc2).div ((hw.pow 2).mul hsinc)
          (mul_ne_zero (pow_ne_zero 2 hw0) hs0))).add
        (continuousAt_const.div (hw.mul (hsinc.pow 2)) (mul_ne_zero hw0 (pow_ne_zero 2 hs0)))
    have h0 : -2*(0:ℝ)^2/(2*π-0)^3-0*Real.cos (0/2)/((2*π-0)^2*Real.sinc (0/2))+
        1/((2*π-0)*Real.sinc (0/2)^2) = 1/(2*π) := by
      simp only [zero_div, Real.sinc_zero, Real.cos_zero, sub_zero]; field_simp; ring
    refine (tendsto_nhdsGT_of_continuousAt hA h0).congr' ?_
    filter_upwards [hev] with φ hφ
    obtain ⟨h1, h2, h3, -⟩ := walk_reflect hφ.1.ne'
    obtain ⟨hsc, hwp, hw2⟩ := hpos φ hφ
    have hφ0 : φ ≠ 0 := hφ.1.ne'
    rw [frameLip_eq_closed hwp hw2, Real.cot_eq_cos_div_sin, h2, h3, h1]
    generalize Real.sinc (φ/2) = σ at hsc ⊢
    generalize Real.cos (φ/2) = γ
    field_simp
    ring
private theorem tendsto_mul_frameBound_half :
    Tendsto (fun φ ↦ φ*frameBound ((2*π-φ)/2)) (𝓝[>] 0) (𝓝 0) := by
  have hpi := pi_pos
  have hev : ∀ᶠ φ in 𝓝[>] (0:ℝ), φ ∈ Ioo 0 π := Ioo_mem_nhdsGT hpi
  have hid : Tendsto (fun φ : ℝ ↦ φ) (𝓝[>] 0) (𝓝 0) :=
    (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
  have h6 := hid.div_const 6
  rw [zero_div] at h6
  refine squeeze_zero' ?_ ?_ h6
  · filter_upwards [hev] with φ hφ
    have h12 := one_div_twelve_le_frameBound (w := (2*π-φ)/2) (by linarith [hφ.2])
      (by linarith [hφ.1])
    exact mul_nonneg hφ.1.le (by linarith)
  · filter_upwards [hev] with φ hφ
    have hp := frameBound_le_pole (w := (2*π-φ)/2) (by linarith [hφ.2]) (by linarith [hφ.1])
    have hq : π/(6*(2*π-(2*π-φ)/2)) ≤ π/(6*π) :=
      div_le_div_of_nonneg_left hpi.le (by positivity) (by linarith [hφ.1])
    have he : π/(6*π) = 1/6 := by field_simp
    exact (mul_le_mul_of_nonneg_left ((hp.trans hq).trans_eq he) hφ.1.le).trans_eq (by ring)
end UnitaryProducts.Paper
end
end
end

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.Dressed UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution :
    let N : ℝ → ℝ := fun x ↦ ∑' n : ℕ+, 2/(4*π^2*(n:ℝ)^2-x^2)
    let S : ℝ → ℝ := fun x ↦ if x=0 then 1 else (x/2)/Real.sin (x/2)
    (∀ x : ℝ, 0 < x → x < 2*π → N x = (1-(x/2)*Real.cot (x/2))/x^2 ∧
      deriv N x = -2/x^3+Real.cot (x/2)/(2*x^2)+1/(4*x*Real.sin (x/2)^2)) ∧
    (∀ w : ℝ, 0 < w → w < 2*π → ∫ t in (0:ℝ)..1, deriv N (t*w) = (N w-1/12)/w) ∧
    Tendsto (fun ϑ ↦ ϑ*S (2*π-ϑ)) (𝓝[>] 0) (𝓝 (2*π)) ∧
    Tendsto (fun ϑ ↦ S ((2*π-ϑ)/2)) (𝓝[>] 0) (𝓝 (π/2)) ∧
    Tendsto (fun ϑ ↦ ϑ*N (2*π-ϑ)) (𝓝[>] 0) (𝓝 (1/(2*π))) ∧
    Tendsto (fun ϑ ↦ ϑ^2*deriv N (2*π-ϑ)) (𝓝[>] 0) (𝓝 (1/(2*π))) ∧
    Tendsto (fun ϑ ↦ ϑ*∫ t in (0:ℝ)..1, deriv N (t*(2*π-ϑ))) (𝓝[>] 0) (𝓝 (1/(4*π^2))) ∧
    Tendsto (fun ϑ ↦ ϑ*(N (2*π-ϑ)-N ((2*π-ϑ)/2)/2+1/24)) (𝓝[>] 0) (𝓝 (1/(2*π))) ∧
    Tendsto (fun ϑ ↦ walkConstant ϑ*ϑ^3) (𝓝[>] 0) (𝓝 (5*π+4)) := by
  intro N S
  have hpi := pi_pos
  obtain ⟨hS, hκ, hN, hN'⟩ := walk_asymptotics
  have hev : ∀ᶠ φ in 𝓝[>] (0:ℝ), φ ∈ Ioo 0 π := Ioo_mem_nhdsGT hpi
  have hNx (x : ℝ) (hx0 : 0 ≤ x) (hx : x < 2*π) : N x = frameBound x := (paper_series_eq hx0 hx).1
  have hDx (x : ℝ) (hx0 : 0 ≤ x) (hx : x < 2*π) : deriv N x = frameLip x :=
    (paper_series_eq hx0 hx).2
  have hIx (x : ℝ) (hx0 : 0 ≤ x) (hx : x < 2*π) :
      ∫ t in (0:ℝ)..1, deriv N (t*x) = (frameBound x-1/12)/x := paper_mean_slope_eq hx0 hx
  have hSx (x : ℝ) (hx0 : 0 ≤ x) (hx : x < 2*π) : S x = walkLogSlope x := walkLogSlope_closed hx0 hx
  have hid : Tendsto (fun φ : ℝ ↦ φ) (𝓝[>] 0) (𝓝 0) :=
    (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
  have hwlim : Tendsto (fun φ : ℝ ↦ 2*π-φ) (𝓝[>] 0) (𝓝 (2*π)) := by
    simpa using tendsto_const_nhds.sub hid
  -- φ(𝒩(w) - 1/12)/w → (1/(2π))/(2π) = 1/(4π²).
  have hQ : Tendsto (fun φ ↦ φ*((frameBound (2*π-φ)-1/12)/(2*π-φ))) (𝓝[>] 0)
      (𝓝 (1/(4*π^2))) := by
    have h := (hN.sub (hid.div_const 12)).div hwlim (by positivity)
    have e : (1/(2*π)-0/12)/(2*π) = 1/(4*π^2) := by field_simp; ring
    rw [e] at h
    exact h.congr fun φ ↦ by simp only [Pi.div_apply]; ring
  -- φc₂ = φ𝒩(w) - φ𝒩(w/2)/2 + φ/24 → 1/(2π), as φ𝒩(w/2) → 0.
  have hC : Tendsto (fun φ ↦ φ*frameBound (2*π-φ)-φ*frameBound ((2*π-φ)/2)/2+φ/24) (𝓝[>] 0)
      (𝓝 (1/(2*π))) := by
    have h := (hN.sub (tendsto_mul_frameBound_half.div_const 2)).add (hid.div_const 24)
    rw [zero_div, zero_div, sub_zero, add_zero] at h
    exact h
  refine ⟨fun x hx0 hx ↦ ⟨(hNx x hx0.le hx).trans (frameBound_eq_closed hx0 hx),
      (hDx x hx0.le hx).trans (frameLip_eq_closed hx0 hx)⟩,
    fun w hw0 hw ↦ (hIx w hw0.le hw).trans (by rw [hNx w hw0.le hw]), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine hS.congr' ?_
    filter_upwards [hev] with φ hφ
    rw [hSx _ (by linarith [hφ.2]) (by linarith [hφ.1])]
  · refine hκ.congr' ?_
    filter_upwards [hev] with φ hφ
    rw [hSx _ (by linarith [hφ.2]) (by linarith [hφ.1])]
  · refine hN.congr' ?_
    filter_upwards [hev] with φ hφ
    rw [hNx _ (by linarith [hφ.2]) (by linarith [hφ.1])]
  · refine hN'.congr' ?_
    filter_upwards [hev] with φ hφ
    rw [hDx _ (by linarith [hφ.2]) (by linarith [hφ.1])]
  · refine hQ.congr' ?_
    filter_upwards [hev] with φ hφ
    rw [hIx _ (by linarith [hφ.2]) (by linarith [hφ.1])]
  · refine hC.congr' ?_
    filter_upwards [hev] with φ hφ
    rw [hNx _ (by linarith [hφ.2]) (by linarith [hφ.1]),
      hNx ((2*π-φ)/2) (by linarith [hφ.2]) (by linarith [hφ.1])]
    ring
  · -- c(φ)φ³ = (φS)²φ/8 + (φS)²(φc₂ + φ𝒩) + 2(φS)κ(φ²𝒩') + 4(φS)²(φ·mean slope).
    have h := ((((hS.pow 2).mul hid).const_mul (1/8)).add
      ((hS.pow 2).mul (hC.add hN))).add
      ((((hS.mul hκ).mul hN').const_mul 2).add (((hS.pow 2).mul hQ).const_mul 4))
    have e : 1/8*((2*π)^2*0)+(2*π)^2*(1/(2*π)+1/(2*π))+
        (2*(2*π*(π/2)*(1/(2*π)))+4*((2*π)^2*(1/(4*π^2)))) = 5*π+4 := by
      field_simp; ring
    rw [e] at h
    refine h.congr fun φ ↦ ?_
    unfold walkConstant walkFrameSharp
    ring
end UnitaryProducts.Paper
