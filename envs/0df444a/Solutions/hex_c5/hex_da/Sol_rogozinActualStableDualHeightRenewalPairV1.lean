-- Prove2me | solution 1 for rogozinActualStableDualHeightRenewalPairV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:24:46.76069+00:00
-- url     : https://prove2.me/submissions/d2a8d769-5db1-4e55-81af-50eb944c596f

import Theorems.hex_8f.hex_64.Thm_rogozinStableSignedRegularityAndNegativeScalingV1
import Theorems.hex_6a.hex_39.Thm_rogozinConstantPositivityPrecludesCompoundPoissonV1
import Theorems.hex_8f.hex_d8.Thm_rogozinActualStableWienerHopfExtensionV1
import Theorems.hex_e7.hex_4d.Thm_rogozinActualRealLadderExponentFromComplexV1
import Theorems.hex_1b.hex_39.Thm_rogozinActualStableHeightPowerSingleClockV1
import Theorems.hex_8b.hex_c6.Thm_rogozinNontrivialBoundaryForcesPositiveHeightConstantV1
import Theorems.hex_92.hex_3e.Thm_actualBivariateLadderPotentialExistsOnCompleteSampleV1
import Theorems.hex_b1.hex_75.Thm_actualScalarRenewalPotentialLaplaceFromTimeTestsV1
import Theorems.hex_41.hex_c0.Thm_simultaneousRegularAdmissibleLaddersOnCompletedNaturalFiltrationV1
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_55.hex_a2.Thm_noncompoundCharacteristicExponentNotZeroV1
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
    (psi : ℝ → ℂ)
    (hPsi : ∀ (t : NNReal) (theta : ℝ),
      (∫ w, Complex.exp (Complex.I * (↑(theta * X t w) : ℂ)) ∂P) =
        Complex.exp (-(↑(t : ℝ) : ℂ) * psi theta))
    (alpha rho : ℝ) (ha : 0 < alpha) (hRho : 0 < rho ∧ rho < 1)
    (hStable : ∀ t : NNReal, 0 < t → ∀ B : Set ℝ, MeasurableSet B →
      P {w | X t w ∈ B} = P {w | ((t:ℝ)^(1/alpha))*X 1 w ∈ B})
    (hPos : ∀ t : NNReal, 0 < t → P {w | 0 ≤ X t w} = ENNReal.ofReal rho)
    (c : ENNReal) (hc : 0 < c)
    (hStrict : ∀ t : NNReal, 0 < t → c ≤ P {w | 0 < X t w}) :
    let N := fun t w => -X t w
    let H (X : NNReal → Ω → ℝ) (F : NNReal → MeasurableSpace Ω) (L : NNReal → Ω → NNReal)
        (U : Measure ℝ) (C p : ℝ) : Prop :=
      IsAdmissibleLocalTimeAtMaximum P F X L ∧ 0 < C ∧
      (∃ φ : ℝ → ℝ,
        (∀ b : ℝ, 0 < b → φ b = C*b^p) ∧
        (∀ (t : NNReal) (b : ℝ), 0 ≤ b →
          (∫ w, let u := inverseLocalTime L t w
            if u = ⊤ then 0 else Real.exp (-b*runningMaximum X (u.untopD 0) w) ∂P) =
            Real.exp (-(t:ℝ)*φ b))) ∧
      (∀ B : Set ℝ, MeasurableSet B → U B = ∫⁻ s : ℝ in Ici 0,
        P {w | let t := inverseLocalTime L s.toNNReal w
          t ≠ ⊤ ∧ runningMaximum X (t.untopD 0) w ∈ B} ∂volume) ∧
      ∀ b : ℝ, 0 < b →
        (∫⁻ y, ENNReal.ofReal (Real.exp (-b*y)) ∂U) = (ENNReal.ofReal (C*b^p))⁻¹
    ∃ (F : NNReal → MeasurableSpace Ω) (Lup Ldown : NNReal → Ω → NNReal)
      (Uup Udown : Measure ℝ) (Cplus Cminus : ℝ),
      ¬ IsSubordinatorProcess P X ∧ ¬ IsSubordinatorProcess P N ∧
      H X F Lup Uup Cplus (alpha*rho) ∧
      H N F Ldown Udown Cminus (alpha*(1-rho)) := by
  classical
  let N := fun t w => -X t w
  have hN := Kyprianou.Ch07.realLevyProcessNegation P X hX
  obtain ⟨hR,hRN,hNS,hNSN,hStableN⟩ := rogozinStableSignedRegularityAndNegativeScalingV1 P X alpha rho hX hRho hStable hPos c hc hStrict
  obtain ⟨F,Lup,Ldown,_,hLup,hLdown⟩ :=
    simultaneousRegularAdmissibleLaddersOnCompletedNaturalFiltrationV1 P X hX hR hRN
  have hNC := rogozinConstantPositivityPrecludesCompoundPoissonV1 P X rho hRho hPos
  obtain ⟨ku,kd,mu,hmu,hKU,hKD,hCU,hCD,hX',hU',hD',heOne,hPathI,hStable',hKU',hKD',
    cp,cm,hcp,hcm,hPower,hBound,_,_⟩ :=
    rogozinActualStableWienerHopfExtensionV1 P (fun t => F t) X Lup Ldown hX hNC hLup hLdown psi hPsi alpha rho hRho hStable hPos
  letI : IsProbabilityMeasure mu := hmu
  let Q := P.prod mu
  let F' (t : NNReal) := (F t).comap (Prod.fst : Ω × NNReal → Ω)
  let X' (t : NNReal) (z : Ω × NNReal) := X t z.1
  let N' (t : NNReal) (z : Ω × NNReal) := -X' t z
  let LU (t : NNReal) (z : Ω × NNReal) := Lup t z.1
  let LD (t : NNReal) (z : Ω × NNReal) := Ldown t z.1
  let e (z : Ω × NNReal) := z.2
  have hCyl (D : Set Ω) : Q (Prod.fst ⁻¹' D) = P D := by
    have hE : (Prod.fst : Ω × NNReal → Ω) ⁻¹' D = D ×ˢ (univ : Set NNReal) := by ext z; simp
    change (P.prod mu) (Prod.fst ⁻¹' D) = P D
    rw [hE,Measure.prod_prod,measure_univ,mul_one]
  have hPos' (t : NNReal) (ht : 0 < t) : Q {z | 0 ≤ X' t z} = ENNReal.ofReal rho := by
    change Q (Prod.fst ⁻¹' {w | 0 ≤ X t w}) = _
    rw [hCyl,hPos t ht]
  have hStrict' (t : NNReal) (ht : 0 < t) : c ≤ Q {z | 0 < X' t z} := by
    change c ≤ Q (Prod.fst ⁻¹' {w | 0 < X t w})
    rw [hCyl]
    exact hStrict t ht
  obtain ⟨_,_,hNS',hNSN',hStableN'⟩ := rogozinStableSignedRegularityAndNegativeScalingV1 Q X' alpha rho hX' hRho hStable' hPos' c hc hStrict'
  have hN' := Kyprianou.Ch07.realLevyProcessNegation Q X' hX'
  have hNegPath : Measurable (fun f : NNReal → ℝ => fun t => -f t) :=
    measurable_pi_iff.mpr (fun t => (measurable_pi_apply t).neg)
  have hPathIN : IndepFun e (fun z t => N' t z) Q := hPathI.comp measurable_id hNegPath
  let Kplus (a b : ℝ) := (ku (a:ℂ) (b:ℂ)).re
  let Kminus (a b : ℝ) := (kd (a:ℂ) (b:ℂ)).re
  obtain ⟨hRealU,hLimU⟩ := rogozinActualRealLadderExponentFromComplexV1 Q X' LU ku hKU' hCU
  obtain ⟨hRealD,hLimD⟩ := rogozinActualRealLadderExponentFromComplexV1 Q N' LD kd hKD' hCD
  have hTimeU (q : ℝ) (hq : 0 < q) : Kplus q 0 = cp*q^rho := by
    simpa only [Kplus,Complex.ofReal_zero,Complex.ofReal_re] using
      congrArg Complex.re (hPower q hq).1
  have hTimeD (q : ℝ) (hq : 0 < q) : Kminus q 0 = cm*q^(1-rho) := by
    simpa only [Kminus,Complex.ofReal_zero,Complex.ofReal_re] using
      congrArg Complex.re (hPower q hq).2
  have hPowU := rogozinActualStableHeightPowerSingleClockV1 Q X' F' LU Kplus alpha rho cp ha hcp hX' hStable' hNS' hU'
    hRealU hTimeU (fun b hb => hLimU b hb.le) e measurable_snd hPathI heOne
  have hPowD := rogozinActualStableHeightPowerSingleClockV1 Q N' F' LD Kminus alpha (1-rho) cm ha hcm hN' hStableN' hNSN' hD'
    hRealD hTimeD (fun b hb => hLimD b hb.le) e measurable_snd hPathIN heOne
  obtain ⟨ξ,hξ⟩ := noncompoundCharacteristicExponentNotZeroV1 P X hX hNC psi hPsi
  have hNorm : (cp:ℂ)*(cm:ℂ)*psi ξ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by exact_mod_cast hcp.ne') (by exact_mod_cast hcm.ne')) hξ
  have hUK : ku 0 (-(Complex.I*(ξ:ℂ))) ≠ 0 := by
    intro hz
    apply hNorm
    rw [hBound ξ,hz,zero_mul]
  have hDK : kd 0 (-(Complex.I*((-ξ:ℝ):ℂ))) ≠ 0 := by
    intro hz
    have hz' : kd 0 (Complex.I*(ξ:ℂ)) = 0 := by simpa using hz
    apply hNorm
    rw [hBound ξ,hz',mul_zero]
  have hCplus : 0 < Kplus 0 1 := by
    simpa only [Kplus,Complex.ofReal_zero,Complex.ofReal_one] using
      rogozinNontrivialBoundaryForcesPositiveHeightConstantV1 P X Lup hX ku hKU ⟨ξ,hUK⟩
  have hCminus : 0 < Kminus 0 1 := by
    simpa only [Kminus,Complex.ofReal_zero,Complex.ofReal_one] using
      rogozinNontrivialBoundaryForcesPositiveHeightConstantV1 P N Ldown hN kd hKD ⟨-ξ,hDK⟩
  have hPot (Y : NNReal → Ω → ℝ) (M : NNReal → Ω → NNReal)
      (hY : IsRealLevyProcess P Y) (hM : IsAdmissibleLocalTimeAtMaximum P (fun t => F t) Y M) :
      ∃ U : Measure ℝ, ∀ B : Set ℝ, MeasurableSet B → U B = ∫⁻ s : ℝ in Ici 0,
        P {w | let t := inverseLocalTime M s.toNNReal w
          t ≠ ⊤ ∧ runningMaximum Y (t.untopD 0) w ∈ B} ∂volume := by
    have hm (t : NNReal) : Measurable (M t) := (hM.2.2.1 t).mono (hM.1.2 t) le_rfl
    have hMono := hM.2.2.2.1.mono (fun _ hw => hw.2.1)
    obtain ⟨V,hV⟩ := actualBivariateLadderPotentialExistsOnCompleteSampleV1 P Y M hY hm hMono
    refine ⟨V.map Prod.snd,?_⟩
    intro B hB
    rw [Measure.map_apply measurable_snd hB,hV _ (measurable_snd hB)]
    rfl
  obtain ⟨Uu,hDefU⟩ := hPot X Lup hX hLup
  obtain ⟨Ud,hDefD⟩ := hPot N Ldown hN hLdown
  have hRealUO := (rogozinActualRealLadderExponentFromComplexV1 P X Lup ku hKU hCU).1
  have hRealDO := (rogozinActualRealLadderExponentFromComplexV1 P N Ldown kd hKD hCD).1
  have hTimeu (t : NNReal) (b : ℝ) (hb : 0 ≤ b) :
      (∫ w, let u := inverseLocalTime Lup t w
        if u = ⊤ then 0 else Real.exp (-b*runningMaximum X (u.untopD 0) w) ∂P) =
        Real.exp (-(t:ℝ)*Kplus 0 b) := by
    simpa only [neg_zero,zero_mul,zero_sub,neg_mul,Kplus] using hRealUO 0 b le_rfl hb t
  have hTimed (t : NNReal) (b : ℝ) (hb : 0 ≤ b) :
      (∫ w, let u := inverseLocalTime Ldown t w
        if u = ⊤ then 0 else Real.exp (-b*runningMaximum N (u.untopD 0) w) ∂P) =
        Real.exp (-(t:ℝ)*Kminus 0 b) := by
    simpa only [neg_zero,zero_mul,zero_sub,neg_mul,Kminus] using hRealDO 0 b le_rfl hb t
  have hLapU := actualScalarRenewalPotentialLaplaceFromTimeTestsV1 P X (fun t => F t) Lup hX hLup (Kplus 0) hTimeu Uu hDefU
  have hLapD := actualScalarRenewalPotentialLaplaceFromTimeTestsV1 P N (fun t => F t) Ldown hN hLdown (Kminus 0) hTimed Ud hDefD
  refine ⟨fun t => F t,Lup,Ldown,Uu,Ud,Kplus 0 1,Kminus 0 1,hNS,hNSN,
    ⟨hLup,hCplus,⟨Kplus 0,fun b hb => (hPowU b hb).trans (mul_comm _ _),hTimeu⟩,hDefU,?_⟩,
    ⟨hLdown,hCminus,⟨Kminus 0,fun b hb => (hPowD b hb).trans (mul_comm _ _),hTimed⟩,hDefD,?_⟩⟩
  · intro b hb
    rw [hLapU b hb.le,hPowU b hb,mul_comm (b^(alpha*rho))]
  · intro b hb
    rw [hLapD b hb.le,hPowD b hb,mul_comm (b^(alpha*(1-rho)))]
