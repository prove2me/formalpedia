-- Prove2me | solution 1 for reflectedNegativeMeanProcessHasSourceSpectrallyNegativeModelV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:54:26.510774+00:00
-- url     : https://prove2.me/submissions/e58b1a66-70d9-4952-9620-960540f1cf41

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_07.hex_b3.Thm_Kyprianou_Ch06_Bridges_realLevyProcessToLeanLevyAEV1
import Theorems.hex_35.hex_33.Thm_Kyprianou_Ch06_Bridges_negRealLevyProcessV2
import Theorems.hex_0f.hex_f6.Thm_realLevyTripletReflectedV1
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
open MeasureTheory ProbabilityTheory
open scoped NNReal
set_option autoImplicit false

private theorem sourceTripletCharFunOfMarginalV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : NNReal → Ω → ℝ) (hX : ∀ t, Measurable (X t))
    (b : ℝ) (sigma2 : NNReal) (nu : Measure ℝ)
    (hν : IsLevyMeasure nu)
    (ht : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 nu)
    (t : NNReal) (q : ℝ) :
    charFun (P.map (X t)) q =
      Complex.exp (((t : ℝ) : ℂ) * Kyprianou.Ch01.levyTripleExponent ⟨b,sigma2,nu,hν⟩ q) := by
  rw [charFun_apply_real, integral_map (hX t).aemeasurable (by fun_prop)]
  have h1 : (fun w => Complex.exp ((q : ℂ) * (X t w : ℂ) * Complex.I)) =
      (fun w => Complex.exp (Complex.I * ((q * X t w : ℝ) : ℂ))) := by
    funext w
    push_cast
    congr 1
    ring
  rw [h1, ht.2.2.2 t q]
  have hIntegrand (x : ℝ) : (Complex.exp (Complex.I * ((q * x : ℝ) : ℂ)) - 1 -
      if |x| < 1 then Complex.I * ((q * x : ℝ) : ℂ) else 0) = levyCompensatedIntegrand q x := by
    unfold levyCompensatedIntegrand
    have h : Complex.I * ((q * x : ℝ) : ℂ) = (x : ℂ) * (q : ℂ) * Complex.I := by push_cast; ring
    rw [h]
    split_ifs <;> simp
  simp only [Kyprianou.Ch01.levyTripleExponent,hIntegrand]


open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06 Kyprianou.Ch08
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (b : ℝ) (s : NNReal) (Pi : Measure ℝ)
    (hX : IsRealLevyProcess P X)
    (hT : IsLevyKhintchineTriplet P X b s Pi)
    (hSpec : Pi (Iio 0) = 0)
    (hInt : Integrable (X 1) P) (hNeg : (∫ w, X 1 w ∂P) < 0) :
    ∃ D : SpectrallyNegativeModel Omega P,
      (∀ t, Measurable (D.X t)) ∧
      (∀ᵐ w ∂P, ∀ t, D.X t w = -X t w) ∧
      Integrable (D.X 1) P ∧ (∫ w, D.X 1 w ∂P) = -(∫ w, X 1 w ∂P) := by
  classical
  let Z (t : NNReal) (w : Omega) := -X t w
  let nu := Pi.map (fun z : ℝ => -z)
  have hZ : IsRealLevyProcess P Z := Kyprianou.Ch06.Bridges.negRealLevyProcessV2 P X hX
  have hZT : IsLevyKhintchineTriplet P Z (-b) s nu :=
    (realLevyTripletReflectedV1 P X b s Pi hT).1
  obtain ⟨Y,hY,hm,he⟩ := Kyprianou.Ch06.Bridges.realLevyProcessToLeanLevyAEV1 P Z hZ
  have hnu : IsLevyMeasure nu := ⟨hZT.1,hZT.2.1⟩
  have hc (t : NNReal) (q : ℝ) : charFun (P.map (Y t)) q =
    Complex.exp (((t : ℝ) : ℂ) * Kyprianou.Ch01.levyTripleExponent ⟨-b,s,nu,hnu⟩ q) := by
    rw [Measure.map_congr (he.mono (fun _ hw => hw t))]
    exact sourceTripletCharFunOfMarginalV1 P Z hZ.1 (-b) s nu hnu hZT t q
  have hn : nu (Ici 0) = 0 := by
    rw [show nu = Pi.map (fun z : ℝ => -z) from rfl,Measure.map_apply measurable_neg measurableSet_Ici]
    have hpre : (fun z : ℝ => -z) ⁻¹' Ici 0 = Iio 0 ∪ {0} := by
      ext z
      change 0 ≤ -z ↔ z < 0 ∨ z = 0
      constructor
      · intro h
        exact lt_or_eq_of_le (by linarith)
      · rintro (h | rfl) <;> linarith
    rw [hpre]
    exact measure_union_null hSpec hT.1
  have he1 : Y 1 =ᵐ[P] fun w => -X 1 w := he.mono fun _ h => h 1
  have hI : Integrable (Y 1) P := hInt.neg.congr he1.symm
  have hM : (∫ w, Y 1 w ∂P) = -(∫ w, X 1 w ∂P) := (integral_congr_ae he1).trans (integral_neg _)
  have hN : ¬ (∀ᵐ w ∂P, Antitone (fun t : NNReal => Y t w)) := by
    intro hh
    have hnn : ∀ᵐ w ∂P, Y 1 w ≤ 0 := by
      filter_upwards [hh] with w hw
      exact (hw (show (0:NNReal) ≤ 1 from zero_le_one)).trans_eq (congrFun hY.start_zero w)
    have hh' := integral_nonpos_of_ae hnn
    linarith
  let D : SpectrallyNegativeModel Omega P := {
    X := Y, levy := hY, triplet := ⟨-b,s,nu,hnu⟩, characteristic := hc,
    negativeJumps := hn, gaussianCoefficient := Real.sqrt (s:ℝ),
    gaussianNonnegative := Real.sqrt_nonneg _,
    gaussianVarianceMatch := Real.sq_sqrt s.property, excludesNegativeSubordinator := hN }
  exact ⟨D,hm,he,hI,hM⟩
