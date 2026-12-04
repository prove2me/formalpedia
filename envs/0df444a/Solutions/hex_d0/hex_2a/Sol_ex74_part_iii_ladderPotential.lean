-- Prove2me | solution 1 for ex74_part_iii_ladderPotential
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:27:31.016033+00:00
-- url     : https://prove2.me/submissions/4b5f984e-e633-4ac3-85ba-a0005a720aa0

import Theorems.hex_a3.hex_9a.Thm_realLevyTripletAndLeftVersionPreservedByCompletionV1
import Theorems.hex_ab.hex_1f.Thm_admissibleLocalTimePreservedByMeasureCompletionV1
import Theorems.hex_c3.hex_08.Thm_stableWeakPositivityAndMarginalsUnderReflectionV1
import Theorems.hex_8f.hex_64.Thm_rogozinStableSignedRegularityAndNegativeScalingV1
import Theorems.hex_c5.hex_da.Thm_rogozinActualStableDualHeightRenewalPairV1
import Theorems.hex_b1.hex_75.Thm_actualScalarRenewalPotentialLaplaceFromTimeTestsV1
import Theorems.hex_46.hex_f8.Thm_continuousAdmissibleMaximumClocksDifferentFiltrationsProportionalV1
import Theorems.hex_77.hex_62.Thm_measureWithStablePowerLaplaceHasRenewalDensityV1

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem stableRenewalDensityFromRegularActualClockPowerV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (F G : NNReal → MeasurableSpace Ω)
    (L M : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X) (hR : IsRegularFor P X 0 (Ici 0))
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hM : IsAdmissibleLocalTimeAtMaximum P G X M)
    (U : Measure ℝ)
    (hU : ∀ B : Set ℝ, MeasurableSet B → U B = ∫⁻ s : ℝ in Ici 0,
      P {w | let t := inverseLocalTime L s.toNNReal w
        t ≠ ⊤ ∧ runningMaximum X (t.untopD 0) w ∈ B} ∂volume)
    (φ : ℝ → ℝ) (C p : ℝ) (hC : 0 < C) (hp : 0 < p)
    (hPow : ∀ b : ℝ, 0 < b → φ b = C*b^p)
    (hTime : ∀ t : NNReal, ∀ b : ℝ, 0 ≤ b →
      (∫ w, let u := inverseLocalTime M t w
        if u = ⊤ then 0 else Real.exp (-b*runningMaximum X (u.untopD 0) w) ∂P) =
        Real.exp (-(t:ℝ)*φ b)) :
    ∃ cPotential : ℝ, 0 < cPotential ∧ ∀ B : Set ℝ, MeasurableSet B →
      U B = ∫⁻ h : ℝ in B ∩ Ioi 0,
        ENNReal.ofReal (cPotential*h^(p-1)/Real.Gamma p) ∂volume := by
  obtain ⟨a,ha,hEq⟩ := continuousAdmissibleMaximumClocksDifferentFiltrationsProportionalV1
    P F G X L M hX hL hM (hL.2.2.2.2.2.2.1 hR) (hM.2.2.2.2.2.2.1 hR)
  let ψ (b : ℝ) := (a:ℝ)*φ b
  have hScaled (t : NNReal) (b : ℝ) (hb : 0 ≤ b) :
      (∫ w, let u := inverseLocalTime L t w
        if u = ⊤ then 0 else Real.exp (-b*runningMaximum X (u.untopD 0) w) ∂P) =
        Real.exp (-(t:ℝ)*ψ b) := by
    have hT : ∀ᵐ w ∂P, inverseLocalTime M (a*t) w = inverseLocalTime L t w := by
      filter_upwards [hEq] with w hw
      unfold inverseLocalTime
      congr 2
      ext s
      change a*t < M s w ↔ t < L s w
      rw [hw]
      exact mul_lt_mul_iff_of_pos_left ha
    calc
      _ = ∫ w, (let u := inverseLocalTime M (a*t) w
          if u = ⊤ then 0 else Real.exp (-b*runningMaximum X (u.untopD 0) w)) ∂P := by
        apply integral_congr_ae
        filter_upwards [hT] with w hw
        simp only [hw]
      _ = Real.exp (-((a*t:NNReal):ℝ)*φ b) := hTime (a*t) b hb
      _ = _ := by congr 1; simp only [NNReal.coe_mul,ψ]; ring
  have haR : 0 < (a:ℝ) := by exact_mod_cast ha
  have haC : 0 < (a:ℝ)*C := mul_pos haR hC
  have hLap := actualScalarRenewalPotentialLaplaceFromTimeTestsV1 P X F L hX hL ψ hScaled U hU
  refine ⟨((a:ℝ)*C)⁻¹, inv_pos.mpr haC, ?_⟩
  apply measureWithStablePowerLaplaceHasRenewalDensityV1 U ((a:ℝ)*C) p haC hp
  intro b hb
  rw [hLap b hb.le,show ψ b = ((a:ℝ)*C)*b^p by dsimp only [ψ]; rw [hPow b hb,mul_assoc]]

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X Xleft : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Lup : NNReal → Omega → NNReal)
    (Pi U : Measure Real)
    (b : Real) (sigma2 : NNReal)
    (alpha rho : Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hLeft : Kyprianou.Ch05.IsLeftLimitVersion P X Xleft)
    (hAlpha : 0 < alpha ∧ alpha < 2)
    (hRho : 0 < rho ∧ rho < 1)
    (hNoSubordinator : (¬ ∀ᵐ omega ∂P,
          Monotone (fun t : NNReal => X t omega)) ∧
      (¬ ∀ᵐ omega ∂P,
          Monotone (fun t : NNReal => -X t omega)))
    (hPositiveJumps : 0 < Pi (Set.Ioi 0))
    (hStableScaling : ∀ t : NNReal, 0 < t ->
       ∀ B : Set Real, MeasurableSet B ->
         P {omega | X t omega ∈ B} =
           P {omega | ((t : Real) ^ (1 / alpha)) * X 1 omega ∈ B})
    (hPositivity : ∀ t : NNReal, 0 < t ->
       P {omega | 0 ≤ X t omega} = ENNReal.ofReal rho)
    (hLocalUp : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hAscendingPotential : ∀ B : Set Real, MeasurableSet B ->
       U B = ∫⁻ s : Real in Set.Ici 0,
         P {omega | let tau :=
           Kyprianou.Ch06.inverseLocalTime Lup (Real.toNNReal s) omega
           tau ≠ ⊤ ∧
           Kyprianou.Ch06.runningMaximum X (tau.untopD 0) omega ∈ B}
         ∂volume) :
    (∃ cPotential : Real, 0 < cPotential ∧
       ∀ B : Set Real, MeasurableSet B ->
         U B = ∫⁻ h : Real in (B ∩ Set.Ioi 0),
           ENNReal.ofReal
             (cPotential * (h ^ (alpha * rho - 1)) /
               Real.Gamma (alpha * rho)) ∂volume) := by
  let Ωc := NullMeasurableSpace Omega P
  let Q := P.completion
  letI : IsProbabilityMeasure Q := ⟨measure_univ (μ := P)⟩
  let Xc : NNReal → Ωc → ℝ := fun t w => X t w
  let Fc : NNReal → MeasurableSpace Ωc := fun t => F t
  let Lc : NNReal → Ωc → NNReal := fun t w => Lup t w
  have hXc : IsRealLevyProcess Q Xc :=
    (realLevyTripletAndLeftVersionPreservedByCompletionV1 P X Xleft b sigma2 Pi hX hTriplet hLeft).1
  have hLc : IsAdmissibleLocalTimeAtMaximum Q Fc Xc Lc :=
    admissibleLocalTimePreservedByMeasureCompletionV1 P F X Lup hLocalUp
  have hUc (B : Set ℝ) (hB : MeasurableSet B) :
      U B = ∫⁻ s : ℝ in Ici 0, Q {w | let t := inverseLocalTime Lc s.toNNReal w
        t ≠ ⊤ ∧ runningMaximum Xc (t.untopD 0) w ∈ B} ∂volume := by
    rw [hAscendingPotential B hB]
    apply lintegral_congr
    intro s
    exact (P.completion_apply _).symm
  letI : Q.IsComplete := Measure.completion.isComplete P
  have hTripc : IsLevyKhintchineTriplet Q Xc b sigma2 Pi :=
    (realLevyTripletAndLeftVersionPreservedByCompletionV1 P X Xleft b sigma2 Pi hX hTriplet hLeft).2.1
  have hPosc (t : NNReal) (ht : 0 < t) :
      Q {w | 0 ≤ Xc t w} = ENNReal.ofReal rho :=
    (P.completion_apply {w : Omega | 0 ≤ X t w}).trans (hPositivity t ht)
  have hStablec (t : NNReal) (ht : 0 < t) (B : Set ℝ) (hB : MeasurableSet B) :
      Q {w | Xc t w ∈ B} = Q {w | ((t:ℝ)^(1/alpha))*Xc 1 w ∈ B} :=
    (P.completion_apply {w : Omega | X t w ∈ B}).trans
      ((hStableScaling t ht B hB).trans
        (P.completion_apply {w : Omega | ((t:ℝ)^(1/alpha))*X 1 w ∈ B}).symm)
  have hStrict (t : NNReal) (ht : 0 < t) : ENNReal.ofReal rho ≤ Q {w | 0 < Xc t w} :=
    ((stableWeakPositivityAndMarginalsUnderReflectionV1 Q Xc alpha rho hXc hRho hStablec hPosc).1 t ht).ge
  have hρpos : 0 < ENNReal.ofReal rho := ENNReal.ofReal_pos.mpr hRho.1
  have hReg := (rogozinStableSignedRegularityAndNegativeScalingV1 Q Xc alpha rho
    hXc hRho hStablec hPosc (ENNReal.ofReal rho) hρpos hStrict).1
  let ψ (θ : ℝ) : ℂ := -(Complex.I * ((b*θ:ℝ):ℂ) - (((sigma2:ℝ)*θ^2/2:ℝ):ℂ) +
    ∫ a, (Complex.exp (Complex.I*((θ*a:ℝ):ℂ)) - 1 -
      (if |a| < 1 then Complex.I*((θ*a:ℝ):ℂ) else 0)) ∂Pi)
  have hψ (t : NNReal) (θ : ℝ) :
      (∫ w, Complex.exp (Complex.I*((θ*Xc t w:ℝ):ℂ)) ∂Q) =
        Complex.exp (-((t:ℝ):ℂ)*ψ θ) := by
    simpa only [ψ,neg_mul_neg] using hTripc.2.2.2 t θ
  obtain ⟨G,M,_,_,_,C,_,_,_,hA,_⟩ :=
    rogozinActualStableDualHeightRenewalPairV1 Q Xc hXc ψ hψ alpha rho hAlpha.1 hRho
      hStablec hPosc (ENNReal.ofReal rho) hρpos hStrict
  obtain ⟨hM,hC,⟨φ,hPower,hTime⟩,_,_⟩ := hA
  exact stableRenewalDensityFromRegularActualClockPowerV1 Q Xc Fc G Lc M hXc hReg hLc hM
    U hUc φ C (alpha*rho) hC (mul_pos hAlpha.1 hRho.1) hPower hTime
