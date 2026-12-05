-- Prove2me | solution 1 for Kyprianou.Ch07.pureJumpCenteredFiniteReplacementV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T10:06:21.888913+00:00
-- url     : https://prove2.me/submissions/9daaf0b1-c2c4-41f8-bf32-5dd64b175638

import Mathlib
import Theorems.hex_1e.hex_04.Thm_Kyprianou_Ch07_unitBandFullyCompensatedModelWithMeanV1
import Theorems.hex_b0.hex_61.Thm_Kyprianou_Ch07_centeredUnitBandPureJumpFullyCompensatedExponentV1
import Theorems.hex_68.hex_d1.Thm_Kyprianou_Ch07_finitePoissonMarginalPerturbationBoundV1
open MeasureTheory ProbabilityTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (b : ℝ)
    (core J K : Measure ℝ)
    (hX : IsRealLevyProcess P X)
    (hT : IsLevyKhintchineTriplet P X b 0 (core + J))
    (hMean : (∫ w, X 1 w ∂P) = 0)
    (hC : IsLevyMeasure core) (hNK : IsLevyMeasure (core + K))
    (hCsup : core (Icc (-1) 1)ᶜ = 0)
    (hJsup : (core + J) (Icc (-1) 1)ᶜ = 0)
    (hKsup : (core + K) (Icc (-1) 1)ᶜ = 0)
    (hJ : J univ < ⊤) (hK : K univ < ⊤)
    (hJi : Integrable (fun z : ℝ => z) J) (hKi : Integrable (fun z : ℝ => z) K)
    (hJK : (∫ z,z ∂J) = (∫ z,z ∂K)) :
    ∃ (Ω' : Type) (m' : MeasurableSpace Ω'),
      letI : MeasurableSpace Ω' := m'
      ∃ (Q : Measure Ω') (hQ : IsProbabilityMeasure Q),
        letI : IsProbabilityMeasure Q := hQ
        ∃ (Y : NNReal → Ω' → ℝ) (b' : ℝ) (R : NNReal),
          IsRealLevyProcess Q Y ∧ IsLevyKhintchineTriplet Q Y b' 0 (core + K) ∧
          Integrable (Y 1) Q ∧ (∫ w, Y 1 w ∂Q) = 0 ∧
          ∀ (q t : ℝ), 0 ≤ q → 0 < t →
            |(∫ w, (if 0 < X t.toNNReal w then 1-Real.exp (-q*X t.toNNReal w) else 0) ∂P) -
              (∫ w, (if 0 < Y t.toNNReal w then 1-Real.exp (-q*Y t.toNNReal w) else 0) ∂Q)| ≤ (R:ℝ)*t := by
  classical
  letI : IsFiniteMeasure J := ⟨hJ⟩
  letI : IsFiniteMeasure K := ⟨hK⟩
  obtain ⟨O₀,m₀,P₀,hP₀,Z,b₀,hZ,_,_,_,hZcf⟩ :=
    Kyprianou.Ch07.unitBandFullyCompensatedModelWithMeanV1 core (-(∫ z,z ∂J)) hC hCsup
  letI : MeasurableSpace O₀ := m₀
  letI : IsProbabilityMeasure P₀ := hP₀
  obtain ⟨O₁,m₁,P₁,hP₁,Y,b₁,hY,hTY,hYi,hYm,hYcf⟩ :=
    Kyprianou.Ch07.unitBandFullyCompensatedModelWithMeanV1 (core+K) 0 hNK hKsup
  letI : MeasurableSpace O₁ := m₁
  letI : IsProbabilityMeasure P₁ := hP₁
  have hXcf := (Kyprianou.Ch07.centeredUnitBandPureJumpFullyCompensatedExponentV1
    P X b (core+J) hX hT hJsup hMean).2
  let g (θ z : ℝ) := Complex.exp (Complex.I * (↑(θ*z):ℂ)) - 1 - Complex.I * (↑(θ*z):ℂ)
  have hCompare {W : Type} [MeasurableSpace W] (PW : Measure W) [IsProbabilityMeasure PW]
      (V : NNReal → W → ℝ) (L : Measure ℝ) [IsFiniteMeasure L]
      (hV : IsRealLevyProcess PW V) (hLi : Integrable (fun z : ℝ => z) L)
      (hLJ : (∫ z,z ∂L) = (∫ z,z ∂J))
      (hVcf : ∀ θ, Integrable (g θ) (core+L) ∧ ∀ t : NNReal,
        (∫ w, Complex.exp (Complex.I * (↑(θ*V t w):ℂ)) ∂PW) =
          Complex.exp ((t:ℝ) * (∫ z,g θ z ∂(core+L))))
      (t : NNReal) (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
      |(∫ w, f (V t w) ∂PW) - (∫ w, f (Z t w) ∂P₀)| ≤ (t:ℝ)*(L univ).toReal := by
    let B := P₀.map (Z t)
    let C := KSATSingleFlip.Connect.compoundPoisson ((t:ENNReal) • L)
    letI : IsProbabilityMeasure B := Measure.isProbabilityMeasure_map (hZ.1 t).aemeasurable
    letI : IsProbabilityMeasure (PW.map (V t)) := Measure.isProbabilityMeasure_map (hV.1 t).aemeasurable
    obtain ⟨hProb,hCF,hBound⟩ := Kyprianou.Ch07.finitePoissonMarginalPerturbationBoundV1 B L t f hf hf0 hf1
    change IsProbabilityMeasure (B ∗ C) at hProb
    letI := hProb
    have hChar {E : Type} [MeasurableSpace E] (U : Measure E)
        (F : E → ℝ) (hF : Measurable F) (θ : ℝ) :
        charFun (U.map F) θ = ∫ w, Complex.exp (Complex.I * (↑(θ*F w):ℂ)) ∂U := by
      rw [charFun_apply_real,integral_map hF.aemeasurable (by fun_prop)]
      congr 1
      funext w
      apply congrArg Complex.exp
      push_cast
      ring
    have hEq : PW.map (V t) = B ∗ C := by
      apply Measure.ext_of_charFun
      funext θ
      rw [hCF θ,hChar PW _ (hV.1 t),show B = P₀.map (Z t) by rfl,hChar P₀ _ (hZ.1 t),
        (hVcf θ).2 t,(hZcf θ).2 t,← Complex.exp_add]
      have hiCore : Integrable (g θ) core := (hZcf θ).1
      have hiL : Integrable (g θ) L := (integrable_add_measure.mp (hVcf θ).1).2
      have hLin : Integrable (fun z : ℝ => (Complex.I*(θ:ℂ))*(z:ℂ)) L :=
        hLi.ofReal.const_mul _
      have he : (∫ z : ℝ, (Complex.exp (Complex.I * (↑(θ*z):ℂ)) - 1) ∂L) =
          (∫ z, g θ z ∂L) + (Complex.I*(θ:ℂ))*((∫ z,z ∂L):ℂ) := by
        rw [← integral_const_mul,← integral_add hiL hLin]
        apply integral_congr_ae
        exact ae_of_all _ fun z => by unfold g; push_cast; ring
      rw [integral_add_measure hiCore hiL,he,integral_complex_ofReal,hLJ]
      apply congrArg Complex.exp
      simp only [g]
      push_cast
      ring
    have hfV : (∫ w,f (V t w) ∂PW) = ∫ z,f z ∂(PW.map (V t)) :=
      (integral_map (hV.1 t).aemeasurable hf.aestronglyMeasurable).symm
    have hfZ : (∫ w,f (Z t w) ∂P₀) = ∫ z,f z ∂B :=
      (integral_map (hZ.1 t).aemeasurable hf.aestronglyMeasurable).symm
    rw [hfV,hfZ,hEq]
    exact hBound
  refine ⟨O₁,m₁,P₁,hP₁,Y,b₁,(J univ).toNNReal+(K univ).toNNReal,hY,hTY,hYi,hYm,?_⟩
  intro q t hq ht
  let f (z : ℝ) := if 0 < z then 1-Real.exp (-q*z) else 0
  have hf : Measurable f := by
    apply Measurable.ite measurableSet_Ioi <;> fun_prop
  have hf0 (z : ℝ) : 0 ≤ f z := by
    dsimp [f]
    split
    · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
    · exact le_rfl
  have hf1 (z : ℝ) : f z ≤ 1 := by
    dsimp [f]
    split
    · linarith [Real.exp_pos (-q*z)]
    · exact zero_le_one
  have hYcf' : ∀ θ, Integrable (g θ) (core+K) ∧ ∀ t : NNReal,
      (∫ w, Complex.exp (Complex.I * (↑(θ*Y t w):ℂ)) ∂P₁) =
        Complex.exp ((t:ℝ)*(∫ z, g θ z ∂(core+K))) := by
    intro θ
    simpa [g] using hYcf θ
  have h1 := hCompare P X J hX hJi rfl hXcf t.toNNReal f hf hf0 hf1
  have h2 := hCompare P₁ Y K hY hKi hJK.symm hYcf' t.toNNReal f hf hf0 hf1
  rw [Real.coe_toNNReal _ ht.le] at h1 h2
  change |(∫ w,f (X t.toNNReal w) ∂P) - (∫ w,f (Y t.toNNReal w) ∂P₁)| ≤
    (((J univ).toNNReal + (K univ).toNNReal : NNReal):ℝ)*t
  rw [NNReal.coe_add,ENNReal.coe_toNNReal_eq_toReal,ENNReal.coe_toNNReal_eq_toReal]
  have h := abs_sub_le (∫ w,f (X t.toNNReal w) ∂P) (∫ w,f (Z t.toNNReal w) ∂P₀) (∫ w,f (Y t.toNNReal w) ∂P₁)
  rw [abs_sub_comm (∫ w,f (Z t.toNNReal w) ∂P₀)] at h
  exact h.trans (by nlinarith [add_le_add h1 h2])
