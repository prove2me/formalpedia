-- Prove2me | solution 1 for RefractedLevy2010.Bridges.shiftedExponentCommonTail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:26:46.379197+00:00
-- url     : https://prove2.me/submissions/636e5886-7715-492a-8a8b-d96e1c5a873b

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_fc.hex_81.Thm_AvramDividend_Classical_bv_exponent_gap_div_tendsto_zero
import Theorems.hex_f9.hex_bc.Thm_AvramDividend_Classical_unbounded_psi_discount_denominator_eventually_linear

open AvramDividend.Classical RefractedLevy2010 MeasureTheory Filter Set
open scoped NNReal Topology ENNReal

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ q : ℝ) (hδ : Standing X δ) (hq : 0 ≤ q) :
    ∃ β : ℝ, 1 ≤ β ∧ ∀ θ ≥ β, q < X.ψ θ - δ*θ ∧ q < X.ψ θ := by
  by_cases hBV : X.BoundedVariation
  · let e := (X.drift - δ) / 2
    have he : 0 < e := half_pos (sub_pos.mpr (hδ.2 hBV))
    have hconv := bv_exponent_gap_div_tendsto_zero X hBV
    obtain ⟨b,hb⟩ := eventually_atTop.mp ((tendsto_order.mp hconv).2 e he)
    refine ⟨max 1 (max b (q/e)), le_max_left _ _, ?_⟩
    intro θ hθ
    have hθ1 : 1 ≤ θ := (le_max_left _ _).trans hθ
    have hθ0 : 0 < θ := lt_of_lt_of_le zero_lt_one hθ1
    have hθb : b ≤ θ := (le_max_left _ _).trans ((le_max_right _ _).trans hθ)
    have hθq : q/e ≤ θ := (le_max_right _ _).trans ((le_max_right _ _).trans hθ)
    have hθq' : q ≤ θ*e := (div_le_iff₀ he).mp hθq
    have hv := (div_lt_iff₀ hθ0).mp (hb θ hθb)
    have h := mul_pos hδ.1 hθ0
    dsimp [e] at hθq' hv
    constructor <;> linarith
  · obtain ⟨β,hβ,hlin⟩ :=
      unbounded_psi_discount_denominator_eventually_linear X hBV q hq δ
    refine ⟨β,hβ,fun θ hθ => ?_⟩
    have hh := hlin θ hθ
    have h := mul_nonneg hδ.1.le (zero_le_one.trans (hβ.trans hθ))
    constructor <;> linarith
