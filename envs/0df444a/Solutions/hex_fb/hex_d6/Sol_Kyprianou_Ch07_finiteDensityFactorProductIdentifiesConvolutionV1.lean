-- Prove2me | solution 1 for Kyprianou.Ch07.finiteDensityFactorProductIdentifiesConvolutionV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T17:00:13.433611+00:00
-- url     : https://prove2.me/submissions/3d890cc0-7d13-4653-9648-01a8b0e3d8ab

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

/-- A product of characteristic transforms, allowing a nonnegative atom in
    the second factor, identifies the corresponding convolution density. -/
theorem solution (F G H : ℝ → ENNReal)
    (hF : Measurable F) (hG : Measurable G) (hH : Measurable H)
    (hFF : (∫⁻ x, F x ∂volume) < ⊤)
    (hGF : (∫⁻ x, G x ∂volume) < ⊤)
    (hHF : (∫⁻ x, H x ∂volume) < ⊤)
    (e : NNReal)
    (hFactor : ∀ θ : ℝ, θ ≠ 0 →
      charFun (volume.withDensity H) θ =
        charFun (volume.withDensity F) θ *
          (((e:ℝ):ℂ) + charFun (volume.withDensity G) θ)) :
    H =ᵐ[volume] (fun x => (e:ENNReal)*F x + lconvolution F G volume x) := by
  classical
  let A := volume.withDensity F
  let B := volume.withDensity G
  let C := volume.withDensity H
  let D := (e:ENNReal) • A + A.conv B
  have finiteDensity (J : ℝ → ENNReal) (h : (∫⁻ x, J x ∂volume) < ⊤) :
      IsFiniteMeasure (volume.withDensity J) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact h
  letI : IsFiniteMeasure A := finiteDensity F hFF
  letI : IsFiniteMeasure B := finiteDensity G hGF
  letI : IsFiniteMeasure C := finiteDensity H hHF
  letI : IsFiniteMeasure ((e:ENNReal) • A) := ⟨by
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top A _)⟩
  letI : IsFiniteMeasure D := by dsimp [D]; infer_instance
  have hD (θ : ℝ) : charFun D θ =
      ((e:ℝ):ℂ) * charFun A θ + charFun A θ * charFun B θ := by
    let f (x : ℝ) := Complex.exp ((θ:ℂ)*(x:ℂ)*Complex.I)
    have hInt (M : Measure ℝ) [IsFiniteMeasure M] : Integrable f M := by
      apply (integrable_const (μ:=M) (1:ℝ)).mono
        (show Measurable f by fun_prop).aestronglyMeasurable
      filter_upwards with x
      rw [norm_one,show ‖f x‖ = 1 by rw [Complex.norm_exp]; simp [Complex.mul_re,Complex.mul_im]]
    have hconv := charFun_conv (μ:=A) (ν:=B) θ
    rw [charFun_apply_real] at hconv
    rw [charFun_apply_real (μ:=D)]
    change (∫ x, f x ∂D) = _
    rw [show D = (e:ENNReal) • A + A.conv B from rfl,
      integral_add_measure (hInt _) (hInt _),integral_smul_measure,hconv]
    rw [charFun_apply_real (μ:=A)]
    simp [f,Complex.real_smul]
  have hEq : charFun C = charFun D := by
    funext θ
    have hc : IsClosed {t : ℝ | charFun C t = charFun D t} :=
      isClosed_eq continuous_charFun continuous_charFun
    have hs : ({(0:ℝ)} : Set ℝ)ᶜ ⊆ {t : ℝ | charFun C t = charFun D t} := by
      intro t ht
      change charFun C t = charFun D t
      rw [hD,hFactor t (by simpa using ht)]
      ring
    have ha := closure_minimal hs hc
    rw [closure_compl_singleton] at ha
    exact ha (mem_univ θ)
  have hCD : C = D := Measure.ext_of_charFun hEq
  have hDensity : D = volume.withDensity (fun x => (e:ENNReal)*F x + lconvolution F G volume x) := by
    change ((e:ENNReal) • volume.withDensity F) + (volume.withDensity F).conv (volume.withDensity G) = _
    rw [conv_withDensity_eq_lconvolution hF hG,
      ← withDensity_smul (e:ENNReal) hF,
      ← withDensity_add_right _ (measurable_lconvolution volume hF hG)]
    rfl
  have hm : Measurable (fun x => (e:ENNReal)*F x + lconvolution F G volume x) :=
    (measurable_const.mul hF).add (measurable_lconvolution volume hF hG)
  exact (withDensity_eq_iff_of_sigmaFinite hH.aemeasurable hm.aemeasurable).mp (hCD.trans hDensity)
