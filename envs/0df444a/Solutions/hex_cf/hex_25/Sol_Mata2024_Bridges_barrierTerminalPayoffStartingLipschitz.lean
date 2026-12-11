-- Prove2me | solution 1 for Mata2024.Bridges.barrierTerminalPayoffStartingLipschitz
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:53:15.469024+00:00
-- url     : https://prove2.me/submissions/a4412712-c83a-4b7e-a9d8-fe6278c2edff

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_df.hex_a8.Thm_Mata2024_Bridges_fixedBandReserveJointVersion
import Theorems.hex_b9.hex_e7.Thm_Mata2024_Bridges_barrierExponentialOccupationVersion
import Theorems.hex_ec.hex_29.Thm_Mata2024_Bridges_payoffClipGlobalLipschitz
import Theorems.hex_da.hex_f0.Thm_Noba2021_reserve_perturbation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q b x y C : ℝ) (hq : 0<q) (hb : 0<b) (hx : 0≤x) (hxy : x≤y) (hy : y≤b) (hC : 0≤C)
    (w : ℝ→ℝ) (hw : ContinuousOn w (Ici 0))
    (hB : ∀ x ≥ 0,∀ y ≥ x,0≤w y-w x ∧ w y-w x≤C*(y-x)) :
    |fullOccupation M q y (barrier M b y) w-fullOccupation M q x (barrier M b x) w| ≤ C*(y-x)/q := by
  let μ := P.prod (expMeasure q)
  letI : IsProbabilityMeasure (expMeasure q) := isProbabilityMeasure_expMeasure hq
  let N : Noba2021.Model P F := ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  let e := y-x
  have he : 0≤e := sub_nonneg.mpr hxy
  have hl : x+e=y := by unfold e; ring
  obtain ⟨X,hmX,hX,hX'⟩ := Mata2024.Bridges.fixedBandReserveJointVersion N b x (Or.inl hb)
  obtain ⟨Y,hmY,hY,hY'⟩ := Mata2024.Bridges.fixedBandReserveJointVersion N b y (Or.inl hb)
  have hs := Noba2021.reserve_perturbation P F N b x e hb hx he (hl ▸ hy)
  dsimp only at hs
  rw [hl] at hs
  have hGap : ∀ᵐ z ∂μ, Y z-X z∈Icc 0 e := by
    have H (p : Ω→Prop) (h : ∀ᵐ ω ∂P,p ω) : ∀ᵐ z ∂μ,p z.1 := Measure.quasiMeasurePreserving_fst.ae h
    filter_upwards [H _ hs,H _ hX',H _ hY'] with z h hX hY
    obtain ⟨ω,t⟩ := z
    rw [hY t,hX t]
    exact (h.2.2 t.toNNReal).2.2
  obtain ⟨hIX,haX⟩ := Mata2024.Bridges.barrierExponentialOccupationVersion M q b x hq hb w hw X hmX hX'
  obtain ⟨hIY,haY⟩ := Mata2024.Bridges.barrierExponentialOccupationVersion M q b y hq hb w hw Y hmY hY'
  have H : ∀ᵐ z ∂μ, |w (Y z)-w (X z)|≤C*e := by
    filter_upwards [hGap] with z h
    have H := hB (X z) (hX z) (Y z) (sub_nonneg.mp h.1)
    rw [abs_of_nonneg H.1]
    exact H.2.trans (mul_le_mul_of_nonneg_left h.2 hC)
  have hI : |(∫ z,w (Y z) ∂μ)-(∫ z,w (X z) ∂μ)| ≤ C*e := by
    rw [← integral_sub hIY hIX]
    refine abs_integral_le_integral_abs.trans ((integral_mono_ae (hIY.sub hIX).abs (integrable_const _) H).trans ?_)
    simp [integral_const]
  rw [haY,haX,← mul_sub,abs_mul,abs_of_pos hq] at hI
  apply (le_div_iff₀ hq).mpr
  simpa only [e,mul_comm (abs _)] using hI
