-- Prove2me | solution 1 for stableTripleRawDensityMassAtOneV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:11:12.445672+00:00
-- url     : https://prove2.me/submissions/af8e8e73-6216-419d-96ea-4df49197f8f5

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

private theorem translatePositiveHalflineLIntegralV1 (v : ℝ)
    (f : ℝ → ENNReal) (hf : Measurable f) :
    (∫⁻ t : ℝ in Ioi 0, f (v+t) ∂volume) = ∫⁻ z : ℝ in Ioi v, f z ∂volume := by
  rw [← lintegral_indicator measurableSet_Ioi,← lintegral_indicator measurableSet_Ioi]
  have he := lintegral_map (μ := (volume : Measure ℝ))
    (hf.indicator (measurableSet_Ioi (a := v))) (by fun_prop : Measurable (fun t : ℝ => v+t))
  rw [(measurePreserving_add_left (volume : Measure ℝ) v).map_eq] at he
  rw [he]
  apply lintegral_congr
  intro t
  have hv : v+t ∈ Ioi v ↔ t ∈ Ioi (0:ℝ) := by
    change v < v+t ↔ 0 < t
    constructor <;> intro h <;> linarith
  simp only [Set.indicator_apply,hv]

private theorem positivePowerTailLIntegralV1 (a v : ℝ) (ha : 0 < a) (hv : 0 < v) :
    (∫⁻ z : ℝ in Ioi v, ENNReal.ofReal (z^(-a-1)) ∂volume) =
      ENNReal.ofReal (v^(-a)/a) := by
  have hp : -a-1 < -1 := by linarith
  have hi : IntegrableOn (fun z : ℝ => z^(-a-1)) (Ioi v) volume :=
    integrableOn_Ioi_rpow_of_lt hp hv
  have hn : 0 ≤ᵐ[volume.restrict (Ioi v)] fun z : ℝ => z^(-a-1) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with z hz
    exact Real.rpow_nonneg (hv.trans hz).le _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,integral_Ioi_rpow_of_lt hp hv]
  congr 1
  rw [show -a-1+1 = -a by ring]
  field_simp [ha.ne'] <;> ring

theorem solution
    (a b : ℝ) (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b)
    (hBetaPrime : ∀ y : ℝ, 0 < y →
      (∫⁻ s : ℝ in Ioi 0, ENNReal.ofReal (s^(b-1) / (s+y)^(a+b)) ∂volume) =
        ENNReal.ofReal ((y^(-a)*Real.Gamma a*Real.Gamma b)/Real.Gamma (a+b)))
    (hBetaOuter : (∫⁻ y : ℝ in Icc 0 1, ENNReal.ofReal ((1-y)^(a-1)*y^(-a)) ∂volume) =
      ENNReal.ofReal (Real.pi / Real.sin (Real.pi*a))) :
    (∫⁻ y : ℝ in Icc 0 1, (∫⁻ v : ℝ in Ici y, (∫⁻ u : ℝ in Ioi 0,
       ENNReal.ofReal ((1-y)^(a-1)*(v-y)^(b-1)/((v+u)^(1+(a+b)))) ∂volume) ∂volume) ∂volume)
      = ENNReal.ofReal ((Real.pi / Real.sin (Real.pi*a)) *
          (Real.Gamma a * Real.Gamma b / Real.Gamma (a+b+1))) := by
  let A := a+b
  have hA : 0 < A := add_pos ha hb
  have hG : 0 < Real.Gamma A := Real.Gamma_pos_of_pos hA
  let c := Real.Gamma a * Real.Gamma b / Real.Gamma (A+1)
  have hc : 0 ≤ c := by positivity
  let f (y : ℝ) := ENNReal.ofReal ((1-y)^(a-1)*y^(-a))
  have hf : Measurable f := by dsimp [f]; fun_prop
  change _ = ENNReal.ofReal ((Real.pi / Real.sin (Real.pi*a))*c)
  have he :
      (∫⁻ y : ℝ in Icc 0 1, (∫⁻ v : ℝ in Ici y, (∫⁻ u : ℝ in Ioi 0,
       ENNReal.ofReal ((1-y)^(a-1)*(v-y)^(b-1)/((v+u)^(1+A))) ∂volume) ∂volume) ∂volume)
      = ∫⁻ y : ℝ in Icc 0 1, ENNReal.ofReal c * f y ∂volume := by
    rw [← restrict_Ioc_eq_restrict_Icc]
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro y hy
    have hy' : 0 < y := hy.1
    have h1y : 0 ≤ 1-y := sub_nonneg.mpr hy.2
    let d := (1-y)^(a-1) / A
    have hd : 0 ≤ d := div_nonneg (Real.rpow_nonneg h1y _) hA.le
    let k (v : ℝ) := ENNReal.ofReal ((v-y)^(b-1)/v^A)
    have hk : Measurable k := by dsimp [k]; fun_prop
    have hInner :
        (∫⁻ v : ℝ in Ici y, (∫⁻ u : ℝ in Ioi 0,
           ENNReal.ofReal ((1-y)^(a-1)*(v-y)^(b-1)/((v+u)^(1+A))) ∂volume) ∂volume)
          = ∫⁻ v : ℝ in Ici y, ENNReal.ofReal d * k v ∂volume := by
      apply setLIntegral_congr_fun measurableSet_Ici
      intro v hv
      have hv' : 0 < v := hy'.trans_le hv
      let C := (1-y)^(a-1)*(v-y)^(b-1)
      have hC : 0 ≤ C := mul_nonneg (Real.rpow_nonneg h1y _) (Real.rpow_nonneg (sub_nonneg.mpr hv) _)
      change (∫⁻ u : ℝ in Ioi 0, ENNReal.ofReal (C/((v+u)^(1+A))) ∂volume) = _
      have hg' : (∫⁻ u : ℝ in Ioi 0, ENNReal.ofReal (C/((v+u)^(1+A))) ∂volume) =
          ∫⁻ u : ℝ in Ioi 0, ENNReal.ofReal C * ENNReal.ofReal ((v+u)^(-A-1)) ∂volume := by
        apply setLIntegral_congr_fun measurableSet_Ioi
        intro u hu
        change ENNReal.ofReal (C/((v+u)^(1+A))) =
          ENNReal.ofReal C * ENNReal.ofReal ((v+u)^(-A-1))
        rw [← ENNReal.ofReal_mul hC,show -A-1 = -(1+A) by ring,
          Real.rpow_neg (add_pos hv' hu).le,div_eq_mul_inv]
      let Q (z : ℝ) := ENNReal.ofReal (z^(-A-1))
      have hQ : Measurable Q := by unfold Q; fun_prop
      rw [hg',lintegral_const_mul _ (by fun_prop)]
      change ENNReal.ofReal C * (∫⁻ u in Ioi (0:ℝ), Q (v+u) ∂volume) = ENNReal.ofReal d * k v
      rw [translatePositiveHalflineLIntegralV1 v Q hQ]
      change ENNReal.ofReal C * (∫⁻ z in Ioi v, ENNReal.ofReal (z^(-A-1)) ∂volume)
        = ENNReal.ofReal d * ENNReal.ofReal ((v-y)^(b-1)/v^A)
      rw [positivePowerTailLIntegralV1 A v hA hv',← ENNReal.ofReal_mul hC,← ENNReal.ofReal_mul hd]
      congr 1
      dsimp [C,d,k]
      rw [Real.rpow_neg hv'.le]
      ring
    change (∫⁻ v : ℝ in Ici y, (∫⁻ u : ℝ in Ioi 0,
      ENNReal.ofReal ((1-y)^(a-1)*(v-y)^(b-1)/((v+u)^(1+A))) ∂volume) ∂volume)
        = ENNReal.ofReal c * f y
    rw [hInner,lintegral_const_mul _ hk,← restrict_Ioi_eq_restrict_Ici]
    have hShift := translatePositiveHalflineLIntegralV1 y k hk
    rw [← hShift]
    have hUeq : (∫⁻ t : ℝ in Ioi 0, k (y+t) ∂volume) =
      ∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (t^(b-1)/(t+y)^(a+b)) ∂volume := by
      apply lintegral_congr
      intro t
      dsimp [k,A]
      rw [show y+t-y = t by ring,add_comm y t]
    rw [hUeq,hBetaPrime y hy',
      ← ENNReal.ofReal_mul hd,← ENNReal.ofReal_mul hc]
    congr 1
    dsimp [d,c,f]
    rw [Real.Gamma_add_one hA.ne']
    field_simp [hA.ne', hG.ne'] <;> ring
  rw [he,lintegral_const_mul _ hf,hBetaOuter,← ENNReal.ofReal_mul hc,mul_comm]
