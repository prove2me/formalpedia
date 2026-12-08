-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_zero_cap_reserve_approximation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T10:58:11.445493+00:00
-- url     : https://prove2.me/submissions/6ae94039-919b-4276-8dde-def10eb27d8a

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (b : ℝ) (hb : 0 ≤ b) (w : Ω) (t : ℝ≥0) :
    let U₀ := riskProcess X 0 (barrierStrategy X 0 0) t w
    let Uᵦ := riskProcess X 0 (barrierStrategy X 0 b) t w
    U₀ ≤ Uᵦ ∧ Uᵦ ≤ U₀+b := by
  by_cases ht : t = 0
  · simp [ht,riskProcess,barrierStrategy,hb]
  · let r := ⨆ s : Icc (0 : ℝ≥0) t, X.X s w
    have H₀ : barrierStrategy X 0 0 t w = max 0 r := by
      simp [barrierStrategy,ht,r]
    have Hᵦ : barrierStrategy X 0 b t w = max 0 (r-b) := by
      simp only [barrierStrategy,ht,if_false,zero_sub,r]
      congr 1
      ring
    simp only [riskProcess,H₀,Hᵦ,zero_add]
    constructor
    · have h : max 0 (r-b) ≤ max 0 r := max_le_max le_rfl (sub_le_self r hb)
      linarith
    · have h : max 0 r ≤ b + max 0 (r-b) := by
        apply max_le
        · exact add_nonneg hb (le_max_left _ _)
        · linarith [le_max_right (0 : ℝ) (r-b)]
      linarith
