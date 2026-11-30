-- Prove2me | solution 1 for AvramDividend.Classical.avram_peskir_continuous_reserve_discounted_clock_budget
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:57:25.30814+00:00
-- url     : https://prove2.me/submissions/93299526-7a85-471a-bc5a-fd97d18fdf19

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Definitions.hex_19.hex_8c.Def_PeskirShiryaev_LocalTime_LTBasic
import Theorems.hex_5b.hex_72.Thm_PeskirShiryaev_LocalTime_LT_curve_formula_strong
import Theorems.hex_a2.hex_76.Thm_AvramDividend_Classical_postPaymentReserve_cadlag_adapted
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open AvramDividend.Classical PeskirShiryaev.LocalTime PeskirShiryaev.LocalTime.LT

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [P.IsComplete]
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (x q : ℝ)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (U M : ℝ≥0 → Ω → ℝ)
    (hU : U = fun t ω => x + X.X t ω - rightLimit D t ω)
    (hUc : ∀ ω, Continuous (fun t => U t ω))
    (hcomplete : ∀ N : Set Ω, MeasurableSet N → P N = 0 →
      MeasurableSet[𝓕.rightCont 0] N)
    (Q V₁ V₂ : IncreasingClock Ω)
    (hMQ : HasBracket P 𝓕.rightCont M Q)
    (hV₁ : Adapted 𝓕.rightCont V₁.value)
    (hV₂ : Adapted 𝓕.rightCont V₂.value)
    (hDclock : ∀ t ω, V₂.value t ω = rightLimit D t ω - rightLimit D 0 ω)
    (hdec : ∀ᵐ ω ∂P, ∀ t, U t ω = U 0 ω + M t ω + V₁.value t ω - V₂.value t ω)
    (c : ℝ≥0 → ℝ) (hc : RegularCurve c) (w : ℝ → ℝ)
    (sd : SideDerivatives c (fun t y => Real.exp (-(q * (t : ℝ))) * w y))
    (hKink : ∀ t, sd.fxPlus t (c t) ≤ sd.fxMinus t (c t))
    (hGrad : ∀ (t : ℝ≥0) ω, Real.exp (-(q * (t : ℝ))) ≤ sd.spaceAverage t (U t ω))
    (hDisc : ClockIntegrable P V₂ (fun t _ => Real.exp (-(q * (t : ℝ)))))
    (hDer : ClockIntegrable P V₂ (fun s ω => sd.spaceAverage s (U s ω)))
    (hGen : ∀ᵐ ω ∂P, ∀ t,
      clockIntegral (timeClock Ω) (fun s v => sd.timeAverage s (U s v)) t ω +
      clockIntegral V₁ (fun s v => sd.spaceAverage s (U s v)) t ω +
      (1 / 2 : ℝ) * clockIntegral Q (fun s v => sd.secondOff s (U s v)) t ω ≤ 0) :
    ∃ (L : IncreasingClock Ω) (J : ℝ≥0 → Ω → ℝ),
      HasCurveLocalTime P 𝓕.rightCont U Q c L ∧
      (∀ ω, Continuous (fun t => J t ω)) ∧
      IsStochInt P 𝓕.rightCont M Q (fun s ω => sd.spaceAverage s (U s ω)) J ∧
      (∀ᵐ ω ∂P, ∀ t,
        clockIntegral Q (fun s v => if U s v = c s then 1 else 0) t ω = 0) ∧
      (∀ᵐ ω ∂P, ∀ (t : ℝ≥0),
        Real.exp (-(q * (t : ℝ))) * w (U t ω) +
          clockIntegral V₂ (fun s _ => Real.exp (-(q * (s : ℝ)))) t ω
          ≤ w (U 0 ω) + J t ω) := by
  have hAdapt : Adapted 𝓕.rightCont U := by
    rw [hU]
    exact (postPaymentReserve_cadlag_adapted X x D hD).2.2
  obtain ⟨L, J, hL, hJ, hInt, hOcc, hEq⟩ :=
    PeskirShiryaev.LocalTime.LT.curve_formula_strong
      hcomplete hUc hAdapt hMQ hV₁ hV₂ hdec hc sd
  refine ⟨L, J, hL, hJ, hInt, hOcc, ?_⟩
  have hLocal : ∀ t ω,
      clockIntegral L (fun s v => sd.jumpOn s (U s v)) t ω ≤ 0 := by
    intro t ω
    unfold clockIntegral
    apply integral_nonpos
    intro s
    unfold SideDerivatives.jumpOn
    dsimp only
    split_ifs with he
    · rw [he]
      exact sub_nonpos.mpr (hKink _)
    · exact le_rfl
  filter_upwards [hEq, hDisc, hDer, hGen] with ω he hd hh hg
  intro t
  have hPay : clockIntegral V₂ (fun s _ => Real.exp (-(q * (s : ℝ)))) t ω ≤
      clockIntegral V₂ (fun s v => sd.spaceAverage s (U s v)) t ω := by
    unfold clockIntegral
    exact integral_mono (hd t) (hh t) (fun s => hGrad s.toNNReal ω)
  have hEqT := he t
  simp only [NNReal.coe_zero, mul_zero, neg_zero, Real.exp_zero, one_mul] at hEqT
  have hLocalT := hLocal t ω
  have hGenT := hg t
  linarith
