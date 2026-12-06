-- Prove2me | solution 1 for Kyprianou.Ch09.Games.sourceZeroMcKeanFormulaV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T03:19:33.823454+00:00
-- url     : https://prove2.me/submissions/8d89173d-7237-44b7-bf63-83b1e7addf0a

import Definitions.hex_c7.hex_90.Def_Kyprianou_Ch09_SourceGame
import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean
import Theorems.hex_72.hex_b8.Thm_Kyprianou_Ch09_Games_sourceZeroMcKeanRatioV1
import Mathlib.MeasureTheory.Integral.Prod
import Theorems.hex_29.hex_c2.Thm_Kyprianou_Ch09_Games_truncatedExpNegMomentFromCDFV1


open MeasureTheory Filter Set
open Kyprianou.Ch09.B1 Kyprianou.Ch09.Games
open scoped NNReal
set_option autoImplicit false

/-- The zero-discount McKean hinge is exactly the book's scale formula.
The formula uses the genuine weak survival CDF of the same infimum. -/
private theorem privatezeroMcKeanScaleCandidateV1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (M : Ω → ℝ) (hm : Measurable M) (hMn : ∀ᵐ w ∂P, 0 ≤ M w)
    (K p r x : ℝ) (ψ W : ℝ → ℝ)
    (hK : 0 < K) (hp : 0 < p) (hr : 0 < r) (hW : IsScale ψ 0 W)
    (hCDF : ∀ t : ℝ, 0 < t → P.real {w | M w ≤ t} = p * W t)
    (hMom : (∫ w, Real.exp (-M w) ∂P) = p/r) :
    let c := p/r
    (∫ w, max (K*c - Real.exp (x - M w)) 0 ∂P) / c =
      putGameCandidate K r (gameLowerBarrier K p r) x W := by
  intro c
  let z := gameLowerBarrier K p r
  let a := x-z
  have hc : 0 < c := div_pos hp hr
  have hcz : Real.exp z = K*c := by
    change Real.exp (Real.log (K*p/r)) = K*c
    rw [mul_div_assoc]
    exact Real.exp_log (mul_pos hK hc)
  have haz : Real.exp x * Real.exp (-a) = K*c := by
    rw [← Real.exp_add, show x + -a = z by dsimp [a]; ring, hcz]
  let f := fun w => Real.exp (-M w)
  let g := fun w => max (f w - Real.exp (-a)) 0
  have hfm : Measurable f := Real.measurable_exp.comp hm.neg
  have hfi : Integrable f P := by
    apply (integrable_const (μ := P) (1:ℝ)).mono' hfm.aestronglyMeasurable
    filter_upwards [hMn] with w hw
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr hw)
  have hgi : Integrable g P := by
    apply hfi.mono' ((hfm.sub measurable_const).max measurable_const).aestronglyMeasurable
    filter_upwards [] with w
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ (Real.exp_nonneg _)) (Real.exp_nonneg _)
  have hLin : (fun w => max (K*c - Real.exp (x - M w)) 0) =
      fun w => (K*c - Real.exp x * f w) + Real.exp x * g w := by
    funext w
    have he : Real.exp (x-M w) = Real.exp x * f w := by
      rw [sub_eq_add_neg, Real.exp_add]
    rw [he]
    have hProd : Real.exp x * g w = max (Real.exp x * f w - K*c) 0 := by
      rw [show g w = max (f w - Real.exp (-a)) 0 from rfl,
        mul_max_of_nonneg _ _ (Real.exp_nonneg x),mul_zero,mul_sub,haz]
    rw [hProd]
    rcases le_or_gt (Real.exp x * f w) (K*c) with h|h
    · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h),add_zero]
    · rw [max_eq_right (sub_nonpos.mpr h.le),max_eq_left (sub_nonneg.mpr h.le)]
      ring
  have hCorr : (∫ w, g w ∂P) = p * ∫ t in (0 : ℝ)..a, Real.exp (-t) * W t := by
    rcases le_or_gt 0 a with h|h
    · rw [show (∫ w, g w ∂P) = ∫ t in Ioc (0:ℝ) a, Real.exp (-t) * P.real {w | M w ≤ t}
          from Kyprianou.Ch09.Games.truncatedExpNegMomentFromCDFV1 P M hm hMn a h,
        intervalIntegral.integral_of_le h, ← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      change Real.exp (-t) * P.real {w | M w ≤ t} = p * (Real.exp (-t)*W t)
      rw [hCDF t ht.1]
      ring
    · have hg0 : g =ᵐ[P] fun _ => (0:ℝ) := by
        filter_upwards [hMn] with w hw
        change max (Real.exp (-M w) - Real.exp (-a)) 0 = _
        rw [max_eq_right (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith)))]
      rw [integral_congr_ae hg0,integral_zero,intervalIntegral.integral_symm,
        intervalIntegral.integral_of_le h.le]
      have hI : (∫ t in Ioc a (0:ℝ), Real.exp (-t) * W t) = 0 := by
        rw [integral_Ioc_eq_integral_Ioo]
        have he : (∫ t in Ioo a (0:ℝ), Real.exp (-t) * W t) =
            ∫ _t in Ioo a (0:ℝ), (0:ℝ) := by
          apply setIntegral_congr_fun measurableSet_Ioo
          intro t ht
          change Real.exp (-t) * W t = 0
          rw [hW.1 _ ht.2,mul_zero]
        rw [he,integral_zero]
      rw [hI,neg_zero,mul_zero]
  rw [hLin]
  have hiF : Integrable (fun w => Real.exp x * f w) P := hfi.const_mul _
  have hiG : Integrable (fun w => Real.exp x * g w) P := hgi.const_mul _
  have hiS : Integrable (fun w => K*c - Real.exp x * f w) P := (integrable_const _).sub hiF
  rw [integral_add hiS hiG,
    integral_sub (f := fun _ : Ω => K*c) (integrable_const _) hiF]
  simp only [integral_const, probReal_univ, one_smul]
  rw [show (∫ w, Real.exp x * f w ∂P) = Real.exp x * (∫ w, f w ∂P)
    from integral_const_mul (Real.exp x) f,
    show (∫ w, Real.exp x * g w ∂P) = Real.exp x * (∫ w, g w ∂P)
    from integral_const_mul (Real.exp x) g]
  change (K*c - Real.exp x * (∫ w, f w ∂P) + Real.exp x * (∫ w, g w ∂P)) / c =
    K - Real.exp x + r * Real.exp x * ∫ t in (0:ℝ)..a, Real.exp (-t)*W t
  rw [show (∫ w, f w ∂P) = c from hMom,hCorr]
  dsimp [c]
  field_simp
  <;> ring


/-- For the constant infinite clock on any independent probability
space, the actual McKean candidate is the one in the high-penalty game. -/
theorem solution {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X S : ℝ≥0 → Ω → ℝ) (ψ W : ℝ → ℝ) (d : ℝ) (Jm : Measure ℝ) (K : ℝ)
    (hX : SourceModel P X F) (hBV : IsBVNegativeLevy P X ψ d S Jm)
    (hMean : Integrable (S 1) P) (hM : (∫ w, S 1 w ∂P) < d)
    (hψ : 0 < ψ 1) (hW : IsScale ψ 0 W) (hK : 0 < K) :
    let p := d - ∫ w, S 1 w ∂P
    let e : E → WithTop ℝ≥0 := fun _ => ⊤
    killedInfimumMoment P ν X e = p / ψ 1 ∧
      mckeanPutFormula P ν X e K = fun x =>
        putGameCandidate K (ψ 1) (gameLowerBarrier K p (ψ 1)) x W := by
  intro p e
  obtain ⟨hI,hN,hC,hLaw⟩ := sourceZeroMcKeanRatioV1 P F X S ψ W d Jm hX hBV hMean hM hψ hW
  let M := fun w => -(hI.mk (pathInfAt X ⊤) w)
  have hm : Measurable M := hI.measurable_mk.neg
  have he : ∀ᵐ w ∂P, M w = -pathInfAt X ⊤ w :=
    hI.ae_eq_mk.mono fun _ h => congrArg Neg.neg h.symm
  have hM0 : ∀ᵐ w ∂P, 0 ≤ M w := by
    filter_upwards [hN,he] with w hn hw
    rw [hw,neg_nonneg]
    exact hn
  have hc : (∫ w, Real.exp (-M w) ∂P) = p / ψ 1 := by
    rw [←hC]
    apply integral_congr_ae
    filter_upwards [he] with w hw
    rw [hw,neg_neg]
  have hCDF (t : ℝ) (ht : 0 < t) : P.real {w | M w ≤ t} = p * W t := by
    rw [← hLaw t ht.le]
    unfold Measure.real
    congr 1
    apply measure_congr
    filter_upwards [he] with w hw
    change (M w ≤ t) = (-pathInfAt X ⊤ w ≤ t)
    rw [hw]
  have hkilled : killedInfimumMoment P ν X e = p / ψ 1 := by
    unfold killedInfimumMoment
    change (∫ w : Ω × E, Real.exp (pathInfAt X ⊤ w.1) ∂(P.prod ν)) = _
    rw [integral_fun_fst (μ := P) (ν := ν) (fun w => Real.exp (pathInfAt X ⊤ w)),
      probReal_univ,one_smul,hC]
  refine ⟨hkilled,?_⟩
  funext x
  unfold mckeanPutFormula
  dsimp only
  rw [hkilled]
  change (∫ w : Ω × E, max (K*(p/ψ 1)-Real.exp (x+pathInfAt X ⊤ w.1)) 0
    ∂(P.prod ν)) / (p/ψ 1) = _
  rw [integral_fun_fst (μ := P) (ν := ν)
    (fun w => max (K*(p/ψ 1)-Real.exp (x+pathInfAt X ⊤ w)) 0),probReal_univ,one_smul]
  have hRep : (∫ w, max (K*(p/ψ 1)-Real.exp (x+pathInfAt X ⊤ w)) 0 ∂P) =
      ∫ w, max (K*(p/ψ 1)-Real.exp (x-M w)) 0 ∂P := by
    apply integral_congr_ae
    filter_upwards [he] with w hw
    rw [hw,sub_neg_eq_add]
  rw [hRep]
  exact privatezeroMcKeanScaleCandidateV1 P M hm hM0 K p (ψ 1) x ψ W hK (sub_pos.mpr hM)
    hψ hW hCDF hc
