-- Prove2me | solution 1 for rogozinStableActualOvershootViaSubordinatorV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:30:37.898881+00:00
-- url     : https://prove2.me/submissions/8c6dc39a-b84c-42d8-a326-7fc907109956

import Theorems.hex_c3.hex_08.Thm_stableWeakPositivityAndMarginalsUnderReflectionV1
import Theorems.hex_c5.hex_da.Thm_rogozinActualStableDualHeightRenewalPairV1
import Theorems.hex_77.hex_62.Thm_measureWithStablePowerLaplaceHasRenewalDensityV1
import Theorems.hex_5a.hex_37.Thm_rogozinStableOvershootMarginalIntegralV1
import Theorems.hex_d8.hex_c2.Thm_rogozinActualPassageLaplaceFromGammaRenewalV1
import Theorems.hex_0b.hex_eb.Thm_rogozinGammaTailLaplaceDeterminesBetaPrimeCDFV1
import Theorems.hex_60.hex_d2.Thm_realLevyProcessPullsBackAlongMeasurePreservingV1
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06 Kyprianou.Ch07
open scoped ENNReal NNReal Topology
set_option autoImplicit false


private theorem rbPhysicalCDF {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : NNReal → Ω → ℝ)
    (F : NNReal → MeasurableSpace Ω) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hNonSub : ¬ IsSubordinatorProcess P X)
    (φ : ℝ → ℝ)
    (hTime : ∀ t : NNReal, ∀ b : ℝ, 0 ≤ b →
      (∫ w, let u := inverseLocalTime L t w
        if u = ⊤ then 0 else Real.exp (-b*runningMaximum X (u.untopD 0) w) ∂P) =
        Real.exp (-(t:ℝ)*φ b))
    (U : Measure ℝ)
    (hU : ∀ B : Set ℝ, MeasurableSet B → U B = ∫⁻ s : ℝ in Ici 0,
      P {w | let t := inverseLocalTime L s.toNNReal w
        t ≠ ⊤ ∧ runningMaximum X (t.untopD 0) w ∈ B} ∂volume)
    (a C p : ℝ) (ha : 0 < a) (hC : 0 < C) (hp : 0 < p) (hp1 : p < 1)
    (hφ : ∀ b : ℝ, 0 < b → φ b = C*b^p)
    (hUDensity : ∀ B : Set ℝ, MeasurableSet B →
      U B = ∫⁻ y : ℝ in B ∩ Ioi 0, ENNReal.ofReal (C⁻¹ * y^(p-1) / Real.Gamma p))
    (hY : Measurable (fun w => X ((firstEntranceTime X 0 (Ioi a) w).untopD 0) w)) :
    ∀ y : ℝ, 0 ≤ y →
      P {w | let T := firstEntranceTime X 0 (Ioi a) w
        T ≠ ⊤ ∧ X (T.untopD 0) w ≤ a+y} = ENNReal.ofReal (rogozinPhi p (y/a)) := by
  let T := firstEntranceTime X 0 (Ioi a)
  let Y := fun w => X ((T w).untopD 0) w
  let ν := (P.restrict {w | T w ≠ ⊤}).map Y
  obtain ⟨hFin,hLap⟩ := rogozinActualPassageLaplaceFromGammaRenewalV1 P X F L hX hL hNonSub φ hTime U hU a C p ha hC hp hφ hUDensity hY
  have hCDF := rogozinGammaTailLaplaceDeterminesBetaPrimeCDFV1 ν p a hp hp1 ha hFin hLap
  intro y hy
  have hEq : ν (Iic (a+y)) = P {w | T w ≠ ⊤ ∧ Y w ≤ a+y} := by
    unfold ν
    rw [Measure.map_apply hY measurableSet_Iic,Measure.restrict_apply (hY measurableSet_Iic)]
    congr 1
    ext w
    change (Y w ≤ a+y ∧ T w ≠ ⊤) ↔ (T w ≠ ⊤ ∧ Y w ≤ a+y)
    exact and_comm
  change P {w | T w ≠ ⊤ ∧ Y w ≤ a+y} = _
  rw [← hEq]
  exact hCDF y hy

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (alpha rho beta : Real)
    (Pi : Measure Real) (b : Real) (sigma2 : NNReal)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hAlpha : 0 < alpha ∧ alpha < 2)
    (hBeta : -1 < beta ∧ beta < 1)
    (hBetaZeroAtOne : alpha = 1 → beta = 0)
    (hStableSymmetry :
      alpha ≠ 1 →
        rho = 1 / 2 +
          Real.arctan (beta * Real.tan (Real.pi * alpha / 2)) /
            (Real.pi * alpha))
    (hRho : 0 < rho ∧ rho < 1)
    (hStableRange : 0 < alpha * rho ∧ alpha * rho < 1 ∧
      0 < alpha * (1 - rho) ∧ alpha * (1 - rho) < 1)
    (hStableScaling : ∀ t : NNReal, 0 < t →
      ∀ B : Set Real, MeasurableSet B →
      P {omega | X t omega ∈ B} =
        P {omega | ((t : Real) ^ (1 / alpha)) * X 1 omega ∈ B})
    (hPositivity : ∀ t : NNReal, 0 < t →
      P {omega | 0 ≤ X t omega} = ENNReal.ofReal rho)
    (hBothJumps : 0 < Pi (Set.Ioi 0) ∧ 0 < Pi (Set.Iio 0))
    (hExitLawMeasurability : ∀ x : Real,
      Measurable (fun omega =>
        x + X ((firstUpOfOne X x omega).untopD 0) omega - 1) ∧
      Measurable (fun omega =>
        -(x + X ((firstDownOfZero X x omega).untopD 0) omega))) :
    (∀ x y : ℝ, x < 1 → 0 ≤ y → P {w | let tau := firstUpOfOne X x w
      tau ≠ ⊤ ∧ x + X (tau.untopD 0) w ≤ 1 + y} =
        let p := alpha*rho
        let a := 1-x
        ∫⁻ t in Ioc (0:ℝ) y, ∫⁻ s in Ioc (0:ℝ) a, ENNReal.ofReal
          (p * Real.sin (Real.pi*p) / Real.pi * (a-s) ^ (p-1) * (s+t) ^ (-p-1))) ∧
    (∀ x y : ℝ, 0 < x → 0 ≤ y → P {w | let tau := firstDownOfZero X x w
      tau ≠ ⊤ ∧ -(x + X (tau.untopD 0) w) ≤ y} =
        let p := alpha*(1-rho)
        let a := x
        ∫⁻ t in Ioc (0:ℝ) y, ∫⁻ s in Ioc (0:ℝ) a, ENNReal.ofReal
          (p * Real.sin (Real.pi*p) / Real.pi * (a-s) ^ (p-1) * (s+t) ^ (-p-1))) := by
  classical
  let Ψ (theta : ℝ) : ℂ :=
    -(Complex.I * (↑(b*theta) : ℂ) -
      (↑(((sigma2 : ℝ)*theta^2)/(2:ℝ)) : ℂ) +
      ∫ z : ℝ, (Complex.exp (Complex.I * (↑(theta*z) : ℂ)) - 1 -
        if |z| < 1 then Complex.I * (↑(theta*z) : ℂ) else 0) ∂Pi)
  have hΨ (t : NNReal) (theta : ℝ) :
      (∫ w, Complex.exp (Complex.I * (↑(theta*X t w) : ℂ)) ∂P) =
        Complex.exp (-(↑(t:ℝ):ℂ) * Ψ theta) := by
    simpa only [Ψ,neg_mul_neg] using hTriplet.2.2.2 t theta
  have hStrict := (stableWeakPositivityAndMarginalsUnderReflectionV1 P X alpha rho hX hRho hStableScaling hPositivity).1
  let c := ENNReal.ofReal rho
  have hc : 0 < c := ENNReal.ofReal_pos.mpr hRho.1
  let P' := P.completion
  letI : IsProbabilityMeasure P' := ⟨measure_univ (μ := P)⟩
  let π : NullMeasurableSpace Omega P → Omega := fun w => w
  have hπ : Measurable π := fun B hB => hB.nullMeasurableSet
  have hmπ : Measure.map π P' = P := by ext B hB; rw [Measure.map_apply hπ hB]; rfl
  let X' (t : NNReal) (w : NullMeasurableSpace Omega P) := X t w
  let N' (t : NNReal) (w : NullMeasurableSpace Omega P) := -X t w
  have hX' := realLevyProcessPullsBackAlongMeasurePreservingV1 P P' π ⟨hπ,hmπ⟩ X hX
  have hN' := Kyprianou.Ch07.realLevyProcessNegation P' X' hX'
  have hΨ' (t : NNReal) (theta : ℝ) :
      (∫ w, Complex.exp (Complex.I * (↑(theta*X' t w) : ℂ)) ∂P') =
        Complex.exp (-(↑(t:ℝ):ℂ) * Ψ theta) := by
    let g (w : Omega) := Complex.exp (Complex.I * (↑(theta*X t w) : ℂ))
    have hg : Measurable g := by
      apply Measurable.cexp
      exact measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_const.mul (hX.1 t)))
    have h := integral_map (μ := P') hπ.aemeasurable hg.aestronglyMeasurable
    rw [hmπ] at h
    exact h.symm.trans (hΨ t theta)
  obtain ⟨F,Lu,Ld,Uu,Ud,Cu,Cd,hNS,hNSN,hDatu,hDatd⟩ :=
    rogozinActualStableDualHeightRenewalPairV1 P' X' hX' Ψ hΨ' alpha rho hAlpha.1 hRho hStableScaling hPositivity c hc
      (fun t ht => le_of_eq (hStrict t ht).symm)
  obtain ⟨hLu,hCu,⟨φu,hφu,hTimeu⟩,hUu,hLapu⟩ := hDatu
  obtain ⟨hLd,hCd,⟨φd,hφd,hTimed⟩,hUd,hLapd⟩ := hDatd
  obtain ⟨hpu,hpu1,hpd,hpd1⟩ := hStableRange
  have hDensu := measureWithStablePowerLaplaceHasRenewalDensityV1 Uu Cu (alpha*rho) hCu hpu hLapu
  have hDensd := measureWithStablePowerLaplaceHasRenewalDensityV1 Ud Cd (alpha*(1-rho)) hCd hpd hLapd
  have hUpClock (x : ℝ) :
      firstUpOfOne X' x = firstEntranceTime X' 0 (Ioi (1-x)) := by
    funext w
    unfold firstUpOfOne firstEntranceTime
    apply congrArg (fun S : Set NNReal => sInf ((fun t : NNReal => (t:WithTop NNReal)) '' S))
    ext t
    simp only [mem_ofPred_eq,mem_Ioi,zero_add]
    constructor <;> rintro ⟨ht,h⟩ <;> exact ⟨ht,by linarith⟩
  have hDownClock (x : ℝ) :
      firstDownOfZero X' x = firstEntranceTime N' 0 (Ioi x) := by
    funext w
    unfold firstDownOfZero firstEntranceTime
    apply congrArg (fun S : Set NNReal => sInf ((fun t : NNReal => (t:WithTop NNReal)) '' S))
    ext t
    simp only [mem_ofPred_eq,mem_Ioi,zero_add]
    change (0 < t ∧ x+X' t w < 0) ↔ (0 < t ∧ N' t w > x)
    constructor <;> rintro ⟨ht,h⟩ <;> refine ⟨ht,?_⟩
    · change x < -X' t w; linarith
    · change x < -X' t w at h; linarith
  have hMu (x : ℝ) :
      Measurable (fun w => X' ((firstEntranceTime X' 0 (Ioi (1-x)) w).untopD 0) w) := by
    have h : Measurable (fun w : NullMeasurableSpace Omega P =>
        x+X' ((firstUpOfOne X' x w).untopD 0) w-1) :=
      (hExitLawMeasurability x).1.comp hπ
    have hf := (h.add_const 1).sub_const x
    rw [hUpClock x] at hf
    convert hf using 1
    funext w
    ring
  have hMd (x : ℝ) :
      Measurable (fun w => N' ((firstEntranceTime N' 0 (Ioi x) w).untopD 0) w) := by
    have h : Measurable (fun w : NullMeasurableSpace Omega P =>
        -(x+X' ((firstDownOfZero X' x w).untopD 0) w)) :=
      (hExitLawMeasurability x).2.comp hπ
    have hf := h.add_const x
    rw [hDownClock x] at hf
    convert hf using 1
    funext w
    dsimp [N',X']; ring
  constructor
  · intro x y hx hy
    have ha : 0 < 1-x := sub_pos.mpr hx
    have hf := rbPhysicalCDF P' X' F Lu hX' hLu hNS φu hTimeu Uu hUu
      (1-x) Cu (alpha*rho) ha hCu hpu hpu1 hφu hDensu (hMu x) y hy
    rw [← hUpClock x] at hf
    rw [rogozinStableOvershootMarginalIntegralV1 (alpha*rho) (1-x) y hpu hpu1 ha hy]
    rw [← hf]
    change P' {w | let T := firstUpOfOne X' x w
      T ≠ ⊤ ∧ x+X' (T.untopD 0) w ≤ 1+y} = _
    congr 1
    ext w
    change (_ ∧ x+X' _ w ≤ 1+y) ↔ (_ ∧ X' _ w ≤ 1-x+y)
    constructor <;> rintro ⟨ht,h⟩ <;> refine ⟨ht,?_⟩ <;> linarith
  · intro x y hx hy
    have hf := rbPhysicalCDF P' N' F Ld hN' hLd hNSN φd hTimed Ud hUd
      x Cd (alpha*(1-rho)) hx hCd hpd hpd1 hφd hDensd (hMd x) y hy
    rw [← hDownClock x] at hf
    rw [rogozinStableOvershootMarginalIntegralV1 (alpha*(1-rho)) x y hpd hpd1 hx hy]
    rw [← hf]
    change P' {w | let T := firstDownOfZero X' x w
      T ≠ ⊤ ∧ -(x+X' (T.untopD 0) w) ≤ y} = _
    congr 1
    ext w
    change (_ ∧ -(x+X' _ w) ≤ y) ↔ (_ ∧ N' _ w ≤ x+y)
    dsimp only [N']
    constructor <;> rintro ⟨ht,h⟩ <;> refine ⟨ht,?_⟩ <;> linarith
