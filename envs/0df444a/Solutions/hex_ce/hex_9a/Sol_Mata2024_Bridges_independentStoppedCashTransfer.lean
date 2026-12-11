-- Prove2me | solution 1 for Mata2024.Bridges.independentStoppedCashTransfer
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T21:40:40.715294+00:00
-- url     : https://prove2.me/submissions/567c689c-c8e7-4885-b8b0-6f7854d6148f

import Theorems.hex_38.hex_10.Thm_Mata2024_Bridges_stoppedRegulatorPrefixCash
import Theorems.hex_df.hex_2e.Thm_Mata2024_Bridges_clockRealHorizonLaw
import Theorems.hex_a0.hex_17.Thm_Mata2024_Bridges_exponentialRealSurvival
import Theorems.hex_a9.hex_92.Thm_Mata2024_Bridges_stoppedDiscountAverage
import Theorems.hex_64.hex_96.Thm_Mata2024_Bridges_pathMeasureSupportNonnegative
import Theorems.hex_2a.hex_b5.Thm_Mata2024_Bridges_independentSegmentTonelli
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem solution {Ω Γ U : Type} [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace U]
    (P : Measure Ω) (Q : Measure Γ) [IsProbabilityMeasure P]
    (X : Ω→U) (Y : Γ→U) (T : Ω→ℝ≥0)
    (hX : Measurable X) (hY : Measurable Y) (hT : Measurable T) (hI : IndepFun T X P)
    (hLaw : P.map X = Q.map Y)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (hTail : ∀ t : ℝ≥0, P {ω | t < T ω} = ENNReal.ofReal (Real.exp (-r*(t:ℝ))))
    (A : ℝ≥0→Ω→ℝ) (B : ℝ≥0→Γ→ℝ) (g : ℝ≥0×U→ℝ) (hmG : Measurable g)
    (hA : ∀ᵐ ω ∂P, Monotone (fun t => A t ω) ∧ 0 ≤ A 0 ω ∧
      (∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t) ∧ ∀ t < T ω, A t ω = g (t,X ω))
    (hB : ∀ᵐ ω ∂Q, Monotone (fun t => B t ω) ∧ 0 ≤ B 0 ω ∧
      (∀ t, ContinuousWithinAt (fun s => B s ω) (Ici t) t) ∧ ∀ t, B t ω = g (t,Y ω)) :
    stoppedNPV P q A T = ∫⁻ ω,discountedIntegral (q+r) (fun t => B t ω) ∂Q := by
  obtain ⟨G,hm,hG⟩ := Mata2024.Bridges.stoppedRegulatorPrefixCash g hmG q hq
  let V (ω : Ω) : ℝ := T ω
  let ν := expMeasure r
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_expMeasure hr
  have hmV : Measurable V := measurable_coe_nnreal_real.comp hT
  have hIV : IndepFun V X P := hI.comp measurable_coe_nnreal_real measurable_id
  have hVL : P.map V = ν := Mata2024.Bridges.clockRealHorizonLaw P T hT r hr hTail
  obtain ⟨hν,hν₀⟩ := Mata2024.Bridges.exponentialRealSurvival r hr
  let M (u : U) := ∫⁻ t,G (u,t) ∂ν
  have hmM : Measurable M := hm.lintegral_prod_right'
  have H := Mata2024.Bridges.independentSegmentTonelli P V X hmV hX hIV
    (fun _ => 1) measurable_const G hm
  simp only [one_mul,hVL] at H
  unfold stoppedNPV
  calc
    _ = ∫⁻ ω,G (X ω,V ω) ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hA] with ω ho
      exact (hG (X ω) (fun t => A t ω) ho.1 ho.2.1 ho.2.2.1 (V ω) (T ω).coe_nonneg
        (fun t ht => ho.2.2.2 t (by exact_mod_cast ht))).symm
    _ = ∫⁻ ω,M (X ω) ∂P := H
    _ = ∫⁻ ω,M (Y ω) ∂Q := by
      rw [← lintegral_map hmM hX,← lintegral_map hmM hY,hLaw]
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [hB] with ω ho
      let F (t : ℝ≥0) := B t ω
      obtain ⟨hSupp,hSFinite⟩ := Mata2024.Bridges.pathMeasureSupportNonnegative F ho.1 ho.2.1 ho.2.2.1
      letI : SFinite (pathMeasure F) := hSFinite
      have hEq : M (Y ω) = ∫⁻ a,(∫⁻ s in Ico (0:ℝ) a,ENNReal.ofReal (Real.exp (-q*s)) ∂pathMeasure F) ∂ν :=
        lintegral_congr_ae (hν₀.mono (fun a ha => hG (Y ω) F ho.1 ho.2.1 ho.2.2.1 a ha.le
          (fun t _ => ho.2.2.2 t)))
      exact hEq.trans (Mata2024.Bridges.stoppedDiscountAverage ν (pathMeasure F) hSupp q r hν)
