-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.verificationOfFiniteHorizonOccupationBudget
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:20:08.214405+00:00
-- url     : https://prove2.me/submissions/7fb6cb2a-26e4-42ee-8dff-68d22e5a621d

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_61.hex_39.Thm_Renaud2019_Parisian_occupation_discount
import Theorems.hex_72.hex_43.Thm_Renaud2019_Parisian_Bridges_occupationCashMeasurable
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q) (f : ℝ → ℝ)
    (D : ℝ → ℝ≥0 → Ω → ℝ) (hD : RealisesValue L p q f D)
    (hBudget : ∀ (x : ℝ) (Dp : ℝ≥0 → Ω → ℝ), IsParisianPolicy L x Dp → ∀ n : ℕ,
      (∫⁻ ω, ∫⁻ t in Icc (0:ℝ) ((n:ℝ)+1),
        ENNReal.ofReal (Real.exp (-q*t-p*
          (negativeOccupation (riskProcess L x Dp) t.toNNReal ω).toReal))
        ∂dividendMeasure Dp ω ∂P) ≤ ENNReal.ofReal (f x)) :
    ∀ x : ℝ, clockPolicyValue L p q x (D x) = optimalValue L p q x := by
  intro x
  obtain ⟨hPol,hVal⟩ := hD.2 x
  have hlo : clockPolicyValue L p q x (D x) ≤ optimalValue L p q x := by
    unfold optimalValue
    have H₀ := le_iSup (fun _ : IsParisianPolicy L x (D x) => clockPolicyValue L p q x (D x)) hPol
    have H₁ := le_iSup (fun H : ℝ≥0 → Ω → ℝ =>
      ⨆ _ : IsParisianPolicy L x H, clockPolicyValue L p q x H) (D x)
    exact H₀.trans H₁
  refine le_antisymm hlo ?_
  unfold optimalValue
  apply iSup_le
  intro Dp
  apply iSup_le
  intro hDp
  rw [hVal,(occupation_discount L hL p q hp hq).2 x Dp hDp]
  let w (ω : Ω) (t : ℝ) := ENNReal.ofReal (Real.exp (-q*t-p*
    (negativeOccupation (riskProcess L x Dp) t.toNNReal ω).toReal))
  let C (n : ℕ) := Icc (0:ℝ) ((n:ℝ)+1)
  let V (n : ℕ) (ω : Ω) := ∫⁻ t in C n, w ω t ∂dividendMeasure Dp ω
  have hC : Monotone C := fun a b hab => Icc_subset_Icc_right (add_le_add_left (Nat.cast_le.mpr hab) 1)
  have he : Ici (0:ℝ) = ⋃ n : ℕ, C n := by
    ext y
    constructor
    · intro hy
      obtain ⟨n,hn⟩ := exists_nat_ge y
      exact mem_iUnion.mpr ⟨n,hy,hn.trans (by linarith)⟩
    · intro hy
      obtain ⟨n,hn⟩ := mem_iUnion.mp hy
      exact hn.1
  have hVm (n : ℕ) : Measurable (V n) :=
    (Renaud2019.Parisian.Bridges.occupationCashMeasurable L Dp x hDp).2 p q _ measurableSet_Icc
  have hV : Monotone V := fun a b hab ω => lintegral_mono' (Measure.restrict_mono (hC hab) le_rfl) le_rfl
  change (∫⁻ ω, ∫⁻ t in Ici (0:ℝ), w ω t ∂dividendMeasure Dp ω ∂P) ≤ _
  simp_rw [he,setLIntegral_iUnion_of_directed _ hC.directed_le]
  rw [lintegral_iSup hVm hV]
  exact iSup_le (hBudget x Dp hDp)
