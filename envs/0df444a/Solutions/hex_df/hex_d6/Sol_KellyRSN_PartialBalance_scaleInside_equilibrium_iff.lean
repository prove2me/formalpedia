-- Prove2me | solution 1 for KellyRSN.PartialBalance.scaleInside_equilibrium_iff
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T12:15:05.588907+00:00
-- url     : https://prove2.me/submissions/cdc4bd7e-64dc-4118-97a2-ca31473568cc

import Mathlib
import Definitions.hex_1f.hex_5a.Def_KellyRSN_PartialBalance_IsKellyRates
import Definitions.hex_9f.hex_37.Def_KellyRSN_PartialBalance_IsEquilibriumDist
import Definitions.hex_6f.hex_47.Def_KellyRSN_PartialBalance_IsPartialBalance
import Definitions.hex_47.hex_da.Def_KellyRSN_PartialBalance_scaleInside

open scoped ENNReal NNReal

open KellyRSN.PartialBalance

lemma scaleInside_cancel (a b y z : ℝ≥0∞) (c : ℝ≥0) (hc1 : c ≠ 1)
    (h : a + b = y + z) (hfin : a + b ≠ ⊤) :
    (c : ℝ≥0∞) * a + b = c * y + z ↔ a = y := by
  have hyz : y + z ≠ ⊤ := h ▸ hfin
  have ha : a ≠ ⊤ := fun h' => hfin (by simp [h'])
  have hb : b ≠ ⊤ := fun h' => hfin (by simp [h'])
  have hy : y ≠ ⊤ := fun h' => hyz (by simp [h'])
  have hz : z ≠ ⊤ := fun h' => hyz (by simp [h'])
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  lift y to ℝ≥0 using hy
  lift z to ℝ≥0 using hz
  norm_cast at h ⊢
  rw [← NNReal.coe_inj] at h ⊢
  rw [← NNReal.coe_inj]
  push_cast at h ⊢
  have hc : (c : ℝ) - 1 ≠ 0 := by
    intro h'
    apply hc1
    exact NNReal.eq (by simpa using (sub_eq_zero.mp h'))
  constructor
  · intro h2
    have : ((c : ℝ) - 1) * ((a : ℝ) - y) = 0 := by linarith
    rcases mul_eq_zero.mp this with h3 | h3
    · exact absurd h3 hc
    · linarith
  · intro h2
    rw [h2] at h ⊢
    linarith

lemma tsum_split_compl {S : Type*} (f : S → ℝ≥0∞) (A : Set S) :
    ∑' k, f k = ∑' k : A, f k + ∑' k : ↑Aᶜ, f k :=
  (ENNReal.summable.tsum_add_tsum_compl ENNReal.summable).symm

theorem solution
    {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (q : S → S → ℝ≥0∞) (hq : IsKellyRates q)
    (π : S → ℝ≥0∞) (hπ : IsEquilibriumDist q π)
    (A : Set S) (c : ℝ≥0) (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    IsEquilibriumDist (scaleInside q A c) π ↔ IsPartialBalance q π A := by
  obtain ⟨hpos, hsum, hbal⟩ := hπ
  have key : ∀ j ∈ A, (π j * ∑' k, scaleInside q A c j k = ∑' k, π k * scaleInside q A c k j ↔
      π j * ∑' k : A, q j k = ∑' k : A, π k * q k j) := by
    intro j hj
    have hout : ∑' k, scaleInside q A c j k = c * ∑' k : A, q j k + ∑' k : ↑Aᶜ, q j k := by
      rw [tsum_split_compl _ A]
      congr 1
      · rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun k => ?_
        simp [scaleInside, hj, k.2]
      · refine tsum_congr fun k => ?_
        have hk : (k : S) ∉ A := k.2
        simp [scaleInside, hk]
    have hin : ∑' k, π k * scaleInside q A c k j
        = c * ∑' k : A, π k * q k j + ∑' k : ↑Aᶜ, π k * q k j := by
      rw [tsum_split_compl _ A]
      congr 1
      · rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun k => ?_
        simp [scaleInside, hj, k.2, mul_left_comm]
      · refine tsum_congr fun k => ?_
        have hk : (k : S) ∉ A := k.2
        simp [scaleInside, hk]
    have horig := hbal j
    rw [tsum_split_compl (fun k => q j k) A, tsum_split_compl (fun k => π k * q k j) A,
      mul_add] at horig
    have hπj : π j ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (hsum ▸ ENNReal.le_tsum j)
    have hfin : π j * ∑' k, q j k ≠ ⊤ := ENNReal.mul_ne_top hπj (hq.2.1 j)
    rw [tsum_split_compl (fun k => q j k) A, mul_add] at hfin
    rw [hout, hin, mul_add, mul_left_comm]
    exact scaleInside_cancel _ _ _ _ c hc1 horig hfin
  constructor
  · rintro ⟨-, -, h⟩ j hj
    exact (key j hj).1 (h j)
  · intro hpb
    refine ⟨hpos, hsum, fun j => ?_⟩
    by_cases hj : j ∈ A
    · exact (key j hj).2 (hpb j hj)
    · have h1 : ∀ k, scaleInside q A c j k = q j k := fun k => by simp [scaleInside, hj]
      have h2 : ∀ k, scaleInside q A c k j = q k j := fun k => by simp [scaleInside, hj]
      simp only [h1, h2]
      exact hbal j
