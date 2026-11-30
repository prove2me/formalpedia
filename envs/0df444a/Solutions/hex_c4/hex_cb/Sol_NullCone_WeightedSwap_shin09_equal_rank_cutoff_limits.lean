-- Prove2me | solution 1 for NullCone.WeightedSwap.shin09_equal_rank_cutoff_limits
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T22:58:03.230257+00:00
-- url     : https://prove2.me/submissions/52f008f5-b782-45a1-be7d-ccf781db5e28

import Theorems.hex_96.hex_95.Thm_NullCone_WeightedSwap_signed_amplitude_eq_overlap
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
This formalization uses the equal-rank cut families of the supplement to the
Null-cone amplitude verification project (SHIN09), pull request 1.
The unnormalized amplitude calculation comes from the shared weighted lemma.
-/

open Finset Filter Topology NullCone.WeightedSwap

private theorem intersect_prefixes (a b c d : ℕ) :
    prefixCut a b ∩ prefixCut c d = prefixCut (min a c) (min b d) := by
  ext i
  cases i <;> simp [prefixCut]

private theorem rank_of_bands (r : RankRoute) (k : ℕ) :
    (firstBand k).card = 6 * (k + 1) ∧ (secondBand r k).card = 6 * (k + 1) := by
  cases r <;>
    simp only [firstBand, secondBand, firstListCount, prefixCut, card_disjSum, card_range] <;> omega

private theorem exhausting_bands (r : RankRoute) :
    Monotone firstBand ∧ Monotone (secondBand r) ∧
    ∀ i, ∃ k, i ∈ firstBand k ∧ i ∈ secondBand r k := by
  refine ⟨?_, ?_, ?_⟩
  · intro k l h
    apply disjSum_mono <;> apply range_mono <;> omega
  · intro k l h
    apply disjSum_mono <;> apply range_mono <;> cases r <;> simp only [firstListCount] <;> omega
  · rintro (i | i) <;> refine ⟨i, ?_⟩ <;> cases r <;>
      simp only [firstBand, secondBand, firstListCount, prefixCut, inl_mem_disjSum,
        inr_mem_disjSum, mem_range] <;> omega

private theorem amplitude_by_rank (w : ℝ) (z : ℂ) (hw : 0 < w) (r : RankRoute) (k : ℕ) :
    signedAmplitude w w z (firstBand k) (secondBand r k) =
      w * (1 - z.re) * (rankValue r k : ℝ) := by
  obtain ⟨href, hamp⟩ := signed_amplitude_eq_overlap w w z (firstBand k) (secondBand r k) hw hw
  have hd : referenceResponse w w z = 1 - z.re := by
    rw [href]
    apply (div_eq_iff (ne_of_gt (add_pos hw hw))).2
    calc
      _ = 2 * (Real.sqrt w * Real.sqrt w) * (1 - z.re) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hw.le]; ring
  obtain ⟨ha, hb⟩ := rank_of_bands r k
  have hint : 2 * (((firstBand k ∩ secondBand r k).card : ℕ) : ℤ) -
      ((6 * (k + 1) : ℕ) : ℤ) = rankValue r k := by
    simp only [firstBand, secondBand, intersect_prefixes]
    cases r <;> simp only [firstListCount, prefixCut, card_disjSum, card_range, rankValue] <;> omega
  have hreal : 2 * ((firstBand k ∩ secondBand r k).card : ℝ) -
      ((6 * (k + 1) : ℕ) : ℝ) = (rankValue r k : ℝ) := by exact_mod_cast hint
  rw [hamp, hd, ha, hb]
  calc
    _ = w * (1 - z.re) *
        (2 * ((firstBand k ∩ secondBand r k).card : ℝ) - ((6 * (k + 1) : ℕ) : ℝ)) := by ring
    _ = _ := by rw [hreal]

theorem solution (w : ℝ) (z : ℂ) (hw : 0 < w) (hγ : z.re < 1) :
    (∀ (r : RankRoute) (k : ℕ),
      (firstBand k).card = 6 * (k + 1) ∧ (secondBand r k).card = 6 * (k + 1)) ∧
    (∀ r : RankRoute, Monotone firstBand ∧ Monotone (secondBand r) ∧
      ∀ i, ∃ k, i ∈ firstBand k ∧ i ∈ secondBand r k) ∧
    (∀ (r : RankRoute) (k : ℕ),
      signedAmplitude w w z (firstBand k) (secondBand r k) =
        w * (1 - z.re) * (rankValue r k : ℝ)) ∧
    Tendsto (fun k => signedAmplitude w w z (firstBand k) (secondBand .aligned k)) atTop atTop ∧
    Tendsto (fun k => signedAmplitude w w z (firstBand k) (secondBand .positive k))
      atTop (𝓝 (2 * w * (1 - z.re))) ∧
    Tendsto (fun k => signedAmplitude w w z (firstBand k) (secondBand .zero k)) atTop (𝓝 0) ∧
    Tendsto (fun k => signedAmplitude w w z (firstBand k) (secondBand .negative k))
      atTop (𝓝 (-(2 * w * (1 - z.re)))) ∧
    Tendsto (fun k => signedAmplitude w w z (firstBand k) (secondBand .opposed k)) atTop atBot := by
  have hscale := mul_pos hw (sub_pos.2 hγ)
  have grow : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
    intro k
    linarith
  refine ⟨rank_of_bands, exhausting_bands, amplitude_by_rank w z hw, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [amplitude_by_rank w z hw, rankValue, Int.cast_mul, Int.cast_ofNat, Int.cast_add,
      Int.cast_natCast]
    convert grow.const_mul_atTop (mul_pos (by norm_num : (0 : ℝ) < 6) hscale) using 1
    ext k
    ring
  · simp only [amplitude_by_rank w z hw, rankValue, Int.cast_ofNat]
    convert (tendsto_const_nhds : Tendsto (fun _ : ℕ => 2 * w * (1 - z.re))
      atTop (𝓝 (2 * w * (1 - z.re)))) using 1
    funext k
    ring
  · simpa only [amplitude_by_rank w z hw, rankValue, Int.cast_zero, mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · simp only [amplitude_by_rank w z hw, rankValue, Int.cast_neg, Int.cast_ofNat]
    convert (tendsto_const_nhds : Tendsto (fun _ : ℕ => -(2 * w * (1 - z.re)))
      atTop (𝓝 (-(2 * w * (1 - z.re))))) using 1
    funext k
    ring
  · simp only [amplitude_by_rank w z hw, rankValue, Int.cast_neg, Int.cast_mul, Int.cast_ofNat,
      Int.cast_add, Int.cast_natCast]
    convert grow.const_mul_atTop_of_neg (mul_neg_of_neg_of_pos (by norm_num : (-2 : ℝ) < 0) hscale)
      using 1
    ext k
    ring
