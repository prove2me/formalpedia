-- Prove2me | solution 1 for Kyprianou.Ch07.actualUnkilledBoundedDualLadderRenewalPackageV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T10:06:07.577203+00:00
-- url     : https://prove2.me/submissions/a7e7f2fd-2839-4f56-a6f8-38f5914abe3b

import Mathlib
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_75.hex_31.Thm_Kyprianou_Ch07_actualRegularLaddersNormalizedBoundaryV1
import Theorems.hex_9f.hex_14.Thm_actualNormalizedComplexLaddersYieldVigonTailAndPositiveRenewalBandV1
import Theorems.hex_87.hex_32.Thm_Kyprianou_Ch06_WorkerC_ladderUnboundedSupremumLaw
import Theorems.hex_26.hex_a7.Thm_Kyprianou_Ch06_closedRightHalfPlaneIdentity
import Theorems.hex_3e.hex_34.Thm_Kyprianou_Ch02_subordinatorExponentComplexLaplaceAnalyticV1
import Theorems.hex_00.hex_a4.Thm_complexExponentialSemigroupParameterUniqueV1
import Theorems.hex_4f.hex_87.Thm_Kyprianou_Ch07_positiveAscendingDriftImpliesCreeping
import Theorems.hex_46.hex_62.Thm_Kyprianou_Ch07_creepingImpliesPositiveAscendingDrift
import Theorems.hex_91.hex_1d.Thm_Kyprianou_Ch05_killedLaplaceExponentSlopeLimitV1
import Theorems.hex_49.hex_7c.Thm_Kyprianou_Ch07_actualLadderTripletZeroKillingFromUnboundedSupremumV1
import Theorems.hex_28.hex_2a.Thm_Kyprianou_Ch07_inverseVigonUnitSupportFiniteHeightMomentV1
import Theorems.hex_43.hex_4b.Thm_actualAscendingHeightExponentPositiveFromNoncompoundV1
import Theorems.hex_b1.hex_75.Thm_actualScalarRenewalPotentialLaplaceFromTimeTestsV1
import Theorems.hex_23.hex_25.Thm_realLevyRunningMaximumPathwiseControlsV1
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05 Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false


private theorem scalarLawFromComplex
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (k : ℂ → ℂ → ℂ)
    (hK : ∀ (a z : ℂ), 0 ≤ a.re → 0 ≤ z.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime L r w
        if t = ⊤ then (0:ℂ) else Complex.exp (-(a *
          (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
          z * (↑(runningMaximum X (t.untopD 0) w) : ℂ))) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*k a z))
    (φ : ℝ → ℝ) (hφ : ∀ q : ℝ, 0 ≤ q → k 0 (q:ℂ) = (φ q:ℂ))
    (r : NNReal) (q : ℝ) (hq : 0 ≤ q) :
    (∫ w, let t := inverseLocalTime L r w
      if t = ⊤ then 0 else Real.exp (-q*runningMaximum X (t.untopD 0) w) ∂P) =
      Real.exp (-(r:ℝ)*φ q) := by
  have hh := hK 0 (q:ℂ) (by simp) (by simpa using hq) r
  rw [hφ q hq] at hh
  have hI : (∫ w, (↑(let t := inverseLocalTime L r w
      if t = ⊤ then 0 else Real.exp (-q*runningMaximum X (t.untopD 0) w) : ℝ) : ℂ) ∂P) =
      (↑(Real.exp (-(r:ℝ)*φ q)) : ℂ) := by
    rw [Complex.ofReal_exp]
    push_cast
    convert hh using 2
    · funext w
      dsimp only
      split <;> simp [Complex.ofReal_exp, neg_mul]
  rw [integral_complex_ofReal] at hI
  exact_mod_cast hI

namespace Kyprianou.Ch07

 theorem _root_.solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Ω → ℝ) (ψ : ℝ → ℂ)
    (b σ : ℝ) (sigma2 : NNReal) (Pi PiD : Measure ℝ)
    (hX : IsRealLevyProcess P X)
    (hNC : ¬ IsCompoundPoissonProcess P X)
    (hND : ¬ IsCompoundPoissonProcess P (fun t w => -X t w))
    (hU : IsRegularFor P X 0 (Ici 0))
    (hD : IsRegularFor P (fun t w => -X t w) 0 (Ici 0))
    (hPi : IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hPiD : IsLevyKhintchineTriplet P (fun t w => -X t w) σ sigma2 PiD)
    (hS : Pi (Ioi 1) = 0) (hSD : PiD (Ioi 1) = 0)
    (hUnb : P {w | BddAbove (range (fun t : NNReal => X t w))} = 0)
    (hUnbD : P {w | BddAbove (range (fun t : NNReal => -X t w))} = 0)
    (hψ : ∀ (t : NNReal) (θ : ℝ),
      (∫ w, Complex.exp (Complex.I * ((θ*X t w : ℝ) : ℂ)) ∂P) =
        Complex.exp (-((t:ℝ):ℂ)*ψ θ)) :
    ∃ (d e : ℝ) (ν μ U W : Measure ℝ) (φ χ : ℝ → ℝ),
      IsKilledLaplaceTriplet 0 d ν φ ∧ IsKilledLaplaceTriplet 0 e μ χ ∧
      (∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal x ∂ν) < ⊤ ∧
      (∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal x ∂μ) < ⊤ ∧
      ν (Ioi 1) = 0 ∧ μ (Ioi 1) = 0 ∧
      (0 < creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) 1 ↔ 0 < d) ∧
      (0 < creepingProbability P (fun t w => -X t w) (fun _ => (⊤ : WithTop NNReal)) 1 ↔ 0 < e) ∧
      (∀ q : ℝ, 0 < q → 0 < φ q) ∧
      (∀ q : ℝ, 0 < q → 0 < χ q) ∧
      U (Iio 0) = 0 ∧ W (Iio 0) = 0 ∧
      (∀ q : ℝ, 0 < q → (∫⁻ z, ENNReal.ofReal (Real.exp (-q*z)) ∂U) = (ENNReal.ofReal (φ q))⁻¹) ∧
      (∀ q : ℝ, 0 < q → (∫⁻ z, ENNReal.ofReal (Real.exp (-q*z)) ∂W) = (ENNReal.ofReal (χ q))⁻¹) ∧
      (∀ y : ℝ, 0 < y → 0 < U (Icc 0 y)) ∧
      (∀ y : ℝ, 0 < y → 0 < W (Icc 0 y)) ∧
      (∀ y : ℝ, 0 < y → ν (Ioi y) = ∫⁻ z : ℝ in Ici 0, Pi (Ioi (y+z)) ∂W) ∧
      (∀ y : ℝ, 0 < y → μ (Ioi y) = ∫⁻ z : ℝ in Ici 0, PiD (Ioi (y+z)) ∂U) := by
  classical
  let Y (t : NNReal) (w : Ω) := -X t w
  have hY := Kyprianou.Ch07.realLevyProcessNegation P X hX
  obtain ⟨F,L,D,ku,kd,hL,hD',hC,hA,hI,hKU,hKD,hCont,hContD,hDiff,hDiffD,hB⟩ :=
    Kyprianou.Ch07.actualRegularLaddersNormalizedBoundaryV1 P X ψ hX hNC hU hD hψ
  have hIA (s : NNReal) (n : Nat) (times : Fin n → NNReal)
      (A : Fin n → Set ℝ) (B : Set Ω) (hAm : ∀ i, MeasurableSet (A i)) (hBm : MeasurableSet[F s] B) :
      P {w | w ∈ B ∧ ∀ i, Y (s+times i) w - Y s w ∈ A i} =
      P B * P {w | ∀ i, Y (times i) w ∈ A i} := by
    let A' (i : Fin n) := (fun x : ℝ => -x) ⁻¹' A i
    have hh := hI s n times A' B (fun i => measurable_neg (hAm i)) hBm
    simpa only [Y,A',Set.mem_preimage,neg_sub,neg_sub_neg] using hh
  have hψD (t : NNReal) (θ : ℝ) :
      (∫ w, Complex.exp (Complex.I * ((θ*Y t w : ℝ) : ℂ)) ∂P) =
        Complex.exp (-((t:ℝ):ℂ)*ψ (-θ)) := by
    simpa only [Y,mul_neg,neg_mul] using hψ t (-θ)
  have hBD (θ : ℝ) : kd 0 (-Complex.I*(θ:ℂ)) * ku 0 (Complex.I*(θ:ℂ)) = ψ (-θ) := by
    simpa only [Complex.ofReal_neg,mul_neg,neg_mul,neg_neg,mul_comm] using hB (-θ)
  obtain ⟨η,d,ν,W,φ,hT,hφ,hW,hWpos,hV⟩ :=
    actualNormalizedComplexLaddersYieldVigonTailAndPositiveRenewalBandV1
      P F X L D b sigma2 Pi hX hNC hPi hL hD' hC hA hI ψ ku kd hψ hKU hKD hB
  obtain ⟨ζ,e,μ,U,χ,hTD,hχ,hUlaw,hUpos,hVD⟩ :=
    actualNormalizedComplexLaddersYieldVigonTailAndPositiveRenewalBandV1
      P F Y D L σ sigma2 PiD hY hND hPiD hD' (by simpa only [Y,neg_neg] using hL)
      hC (fun t => (hA t).neg) hIA (fun θ => ψ (-θ)) kd ku hψD hKD
      (by simpa only [Y,neg_neg] using hKU) hBD
  have hη := actualLadderTripletZeroKillingFromUnboundedSupremumV1 P F X L hX hL hC hA hI hUnb ku hKU η d ν φ hT hφ
  have hζ := actualLadderTripletZeroKillingFromUnboundedSupremumV1 P F Y D hY hD' hC (fun t => (hA t).neg) hIA hUnbD kd hKD ζ e μ χ hTD hχ
  subst η
  subst ζ
  obtain ⟨hνs,hνm⟩ := inverseVigonUnitSupportFiniteHeightMomentV1 Pi ν W 0 d φ hT hS hV
  obtain ⟨hμs,hμm⟩ := inverseVigonUnitSupportFiniteHeightMomentV1 PiD μ U 0 e χ hTD hSD hVD
  have hSlope (f : ℂ → ℂ) (j a : ℝ) (v : Measure ℝ) (g : ℝ → ℝ)
      (hTr : IsKilledLaplaceTriplet j a v g)
      (hf : ∀ q : ℝ, 0 ≤ q → f (q:ℂ) = (g q:ℂ)) :
      Tendsto (fun q : ℝ => (f (q:ℂ)).re/q) atTop (𝓝 a) := by
    apply (killedLaplaceExponentSlopeLimitV1 j a v g hTr).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with q hq
    simp [hf q hq]

  have hRealU := scalarLawFromComplex P X L ku hKU φ hφ
  have hRealD := scalarLawFromComplex P Y D kd hKD χ hχ
  have hCreep (Z : NNReal → Ω → ℝ) (T : NNReal → Ω → NNReal) (k : ℂ → ℂ → ℂ)
      (hZ : IsRealLevyProcess P Z) (hN : ¬ IsCompoundPoissonProcess P Z)
      (hT : IsAdmissibleLocalTimeAtMaximum P F Z T)
      (a : ℝ) (v : Measure ℝ) (f : ℝ → ℝ)
      (hv : IsKilledLaplaceTriplet 0 a v f)
      (hR : ∀ q : ℝ, 0 ≤ q → k 0 (q:ℂ) = (f q:ℂ))
      (hK : ∀ (α z : ℂ), 0 ≤ α.re → 0 ≤ z.re → ∀ r : NNReal,
        (∫ w, let t := inverseLocalTime T r w
          if t = ⊤ then (0:ℂ) else Complex.exp (-(α *
            (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
            z * (↑(runningMaximum Z (t.untopD 0) w) : ℂ))) ∂P) =
          Complex.exp (-(↑(r : ℝ) : ℂ)*k α z)) :
      0 < creepingProbability P Z (fun _ => (⊤ : WithTop NNReal)) 1 ↔ 0 < a := by
    constructor
    · intro h
      obtain ⟨a₀,ha₀,hlim⟩ := creepingImpliesPositiveAscendingDrift
        P Z F T k hZ hN hT (by simpa only [neg_add,neg_mul,sub_eq_add_neg] using hK) 1 zero_lt_one h
      simpa only [tendsto_nhds_unique hlim (hSlope (k 0) 0 a v f hv hR)] using ha₀
    · intro h
      exact positiveAscendingDriftImpliesCreeping P Z F T k hZ hN hT
        (by simpa only [neg_add,neg_mul,sub_eq_add_neg] using hK) 1 zero_lt_one
        ⟨a,h,hSlope (k 0) 0 a v f hv hR⟩
  have hSupp (Z : NNReal → Ω → ℝ) (T : NNReal → Ω → NNReal) (M : Measure ℝ)
      (hZ : IsRealLevyProcess P Z)
      (hLaw : ∀ B : Set ℝ, MeasurableSet B → M B = ∫⁻ r : ℝ in Ici 0,
        P {w | let t := inverseLocalTime T r.toNNReal w
          t ≠ ⊤ ∧ runningMaximum Z (t.untopD 0) w ∈ B} ∂volume) :
      M (Iio 0) = 0 := by
    rw [hLaw _ measurableSet_Iio]
    have hh (r : ℝ) : P {w | let t := inverseLocalTime T r.toNNReal w
        t ≠ ⊤ ∧ runningMaximum Z (t.untopD 0) w ∈ Iio (0:ℝ)} = 0 := by
      apply measure_mono_null _ (ae_iff.mp (realLevyRunningMaximumPathwiseControlsV1 P Z hZ))
      intro w hw h
      exact not_lt_of_ge (h.2.2.2.1 _) hw.2
    simp_rw [hh,lintegral_zero]
  have hChar (Z : NNReal → Ω → ℝ) (T : NNReal → Ω → NNReal)
      (k : ℂ → ℂ → ℂ)
      (hK : ∀ (a z : ℂ), 0 ≤ a.re → 0 ≤ z.re → ∀ r : NNReal,
        (∫ w, let t := inverseLocalTime T r w
          if t = ⊤ then (0:ℂ) else Complex.exp (-(a *
            (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
            z * (↑(runningMaximum Z (t.untopD 0) w) : ℂ))) ∂P) =
          Complex.exp (-(↑(r : ℝ) : ℂ)*k a z))
      (c : ℂ) (hc : c.re = 0) (r : NNReal) :
      (∫ w, let t := inverseLocalTime T r w
        if t = ⊤ then (0:ℂ) else Complex.exp (c *
          (↑(runningMaximum Z (t.untopD 0) w) : ℂ)) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*k 0 (-c)) := by
    simpa only [zero_mul,zero_add,neg_mul,neg_neg] using hK 0 (-c) (by simp) (by simp [hc]) r
  have hUlawX (B : Set ℝ) (hB₀ : MeasurableSet B) : U B = ∫⁻ r : ℝ in Ici 0,
      P {w | let t := inverseLocalTime L r.toNNReal w
        t ≠ ⊤ ∧ runningMaximum X (t.untopD 0) w ∈ B} ∂volume := by
    simpa only [Y,neg_neg] using hUlaw B hB₀
  have hPosU : ∀ q : ℝ, 0 < q → 0 < φ q :=
    actualAscendingHeightExponentPositiveFromNoncompoundV1 P X F L D b sigma2
      Pi ν W 0 d φ ψ (ku 0) (kd 0) hX hNC hPi hL hD' hT hRealU hφ
      (fun r q hq => by simpa only [hχ q hq,Complex.ofReal_re] using hRealD r q hq)
      hψ (fun r θ => hChar X L ku hKU _ (by simp [Complex.mul_re]) r)
      (fun r θ => by simpa only [neg_neg] using (hChar Y D kd hKD (-(Complex.I*(θ:ℂ))) (by simp [Complex.mul_re]) r))
      (by simpa only [neg_mul] using hB) hW U hUlawX
  have hPosD : ∀ q : ℝ, 0 < q → 0 < χ q :=
    actualAscendingHeightExponentPositiveFromNoncompoundV1 P Y F D L σ sigma2
      PiD μ U 0 e χ (fun θ => ψ (-θ)) (kd 0) (ku 0) hY hND hPiD hD'
      (by simpa only [Y,neg_neg] using hL) hTD hRealD hχ
      (fun r q hq => by simpa only [hφ q hq,Complex.ofReal_re,Y,neg_neg] using hRealU r q hq)
      hψD (fun r θ => hChar Y D kd hKD (Complex.I*(θ:ℂ)) (by simp [Complex.mul_re]) r)
      (fun r θ => by simpa only [Y,neg_neg] using (hChar X L ku hKU (-(Complex.I*(θ:ℂ))) (by simp [Complex.mul_re]) r))
      (by simpa only [neg_mul] using hBD) hUlaw W hW
  refine ⟨d,e,ν,μ,U,W,φ,χ,hT,hTD,hνm,hμm,hνs,hμs,
    hCreep X L ku hX hNC hL d ν φ hT hφ hKU,
    hCreep Y D kd hY hND hD' e μ χ hTD hχ hKD,
    hPosU,hPosD,hSupp X L U hX hUlawX,hSupp Y D W hY hW,
    fun q hq => actualScalarRenewalPotentialLaplaceFromTimeTestsV1 P X F L hX hL φ hRealU U hUlawX q hq.le,
    fun q hq => actualScalarRenewalPotentialLaplaceFromTimeTestsV1 P Y F D hY hD' χ hRealD W hW q hq.le,
    hUpos,hWpos,hV,hVD⟩
end Kyprianou.Ch07
