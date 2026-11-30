-- Prove2me | solution 1 for AvramDividend.BailOut.theorem3_double_barrier_optimal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:54:29.383803+00:00
-- url     : https://prove2.me/submissions/59fcff74-0d82-4961-b392-6747978c1118

import Theorems.hex_6f.hex_43.Thm_AvramDividend_BailOut_dStar_finite
import Theorems.hex_00.hex_c1.Thm_AvramDividend_BailOut_bailout_verification
import Theorems.hex_8d.hex_85.Thm_AvramDividend_BailOut_vbar_dstar_props
import Theorems.hex_e5.hex_a0.Thm_AvramDividend_BailOut_double_barrier_exists_pos
import Theorems.hex_5d.hex_f4.Thm_AvramDividend_BailOut_double_barrier_exists_zero
import Theorems.hex_5f.hex_39.Thm_AvramDividend_BailOut_double_barrier_value_pos
import Theorems.hex_78.hex_0a.Thm_AvramDividend_BailOut_double_barrier_value_zero
import Theorems.hex_4a.hex_34.Thm_AvramDividend_BailOut_lemma2_ii_dstar_zero_iff

open MeasureTheory
open scoped NNReal ENNReal

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} (Lv : AvramDividend.BailOut.SpectrallyNegativeLevy P 𝓕)
    (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q) {φ : ℝ} (hφ : 1 < φ)
    {W : ℝ → ℝ} (hW : Lv.triplet.IsScaleFunction q W) :
    AvramDividend.BailOut.dStar q φ W < ⊤ ∧
      ∀ x : ℝ, 0 ≤ x →
        AvramDividend.BailOut.optimalValue Lv q φ x =
            ((AvramDividend.BailOut.vbar Lv q φ W (AvramDividend.BailOut.dStar q φ W).toReal x : ℝ) : EReal) ∧
          (∃ π : AvramDividend.BailOut.Policy Ω,
            AvramDividend.BailOut.IsDoubleBarrier Lv (AvramDividend.BailOut.dStar q φ W).toReal x π) ∧
          ∀ π : AvramDividend.BailOut.Policy Ω,
            AvramDividend.BailOut.IsDoubleBarrier Lv (AvramDividend.BailOut.dStar q φ W).toReal x π →
            AvramDividend.BailOut.IsAdmissible Lv q x π ∧
              AvramDividend.BailOut.policyValue P q φ π = AvramDividend.BailOut.optimalValue Lv q φ x := by
  open AvramDividend.BailOut in
  have hfin : dStar q φ W < ⊤ := dStar_finite Lv hL hq hφ hW
  refine ⟨hfin, fun x hx => ?_⟩
  set a := (dStar q φ W).toReal with ha_def
  -- upper bound
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := vbar_dstar_props Lv hL hq hφ hW
  have hup : optimalValue Lv q φ x ≤ ((vbar Lv q φ W a x : ℝ) : EReal) := by
    unfold optimalValue
    exact iSup_le fun π => bailout_verification Lv hL hq hφ _ h1 h2 h3 h4 h5 h6 x hx π.1 π.2
  -- value of double-barrier policies
  have hval : ∀ π : Policy Ω, IsDoubleBarrier Lv a x π →
      IsAdmissible Lv q x π ∧ policyValue P q φ π = ((vbar Lv q φ W a x : ℝ) : EReal) := by
    intro π hπ
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ a) with h0 | hpos
    · have hd0 : dStar q φ W = 0 := by
        rcases (ENNReal.toReal_eq_zero_iff _).mp h0.symm with h | h
        · exact h
        · exact absurd h hfin.ne
      have hc : Lv.triplet.σ = 0 ∧ Lv.triplet.ν (Set.Iio 0) ≤ ENNReal.ofReal (q / (φ - 1)) := by
        by_contra hc
        have := (lemma2_ii_dstar_zero_iff Lv hL hq hφ hW).2 hc
        rw [hd0] at this; exact lt_irrefl _ this
      have hν : Lv.triplet.ν (Set.Iio 0) < ⊤ := lt_of_le_of_lt hc.2 ENNReal.ofReal_lt_top
      have h0' : a = 0 := h0.symm
      rw [h0'] at hπ ⊢
      exact double_barrier_value_zero Lv hL hq hφ hW hc.1 hν x hx π hπ
    · exact double_barrier_value_pos Lv hL hq hφ hW a hpos x hx π hπ
  have hex : ∃ π : Policy Ω, IsDoubleBarrier Lv a x π := by
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ a) with h0 | hpos
    · have hd0 : dStar q φ W = 0 := by
        rcases (ENNReal.toReal_eq_zero_iff _).mp h0.symm with h | h
        · exact h
        · exact absurd h hfin.ne
      have hc : Lv.triplet.σ = 0 ∧ Lv.triplet.ν (Set.Iio 0) ≤ ENNReal.ofReal (q / (φ - 1)) := by
        by_contra hc
        have := (lemma2_ii_dstar_zero_iff Lv hL hq hφ hW).2 hc
        rw [hd0] at this; exact lt_irrefl _ this
      have hν : Lv.triplet.ν (Set.Iio 0) < ⊤ := lt_of_le_of_lt hc.2 ENNReal.ofReal_lt_top
      have h0' : a = 0 := h0.symm
      rw [h0']
      exact double_barrier_exists_zero Lv hL hc.1 hν x hx
    · exact double_barrier_exists_pos Lv a hpos x hx
  obtain ⟨π₀, hπ₀⟩ := hex
  have heq : optimalValue Lv q φ x = ((vbar Lv q φ W a x : ℝ) : EReal) := by
    refine le_antisymm hup ?_
    obtain ⟨hadm, hv⟩ := hval π₀ hπ₀
    rw [← hv]
    unfold optimalValue
    exact le_iSup (fun π : {π : Policy Ω // IsAdmissible Lv q x π} => policyValue P q φ π.1) ⟨π₀, hadm⟩
  refine ⟨heq, ⟨π₀, hπ₀⟩, fun π hπ => ?_⟩
  obtain ⟨hadm, hv⟩ := hval π hπ
  exact ⟨hadm, hv.trans heq.symm⟩
