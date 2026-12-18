-- Prove2me | solution 1 for DuelingMultiPieces.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:08:12.413643+00:00
-- url     : https://prove2.me/submissions/52765406-4680-4a91-af3d-71ea65a5480c

import Mathlib
import Definitions.hex_d9.hex_0f.Def_DuelingMultiPieces_Model
import Definitions.hex_e2.hex_7a.Def_DuelingMultiPieces_SpikedDensities

namespace DuelingMultiPieces

open MeasureTheory Set

namespace Aux

lemma cutPt_zero {k : ℕ} (x : Fin k → ℝ) : cutPt x 0 = 0 := by simp [cutPt]

lemma cutPt_of_gt {k : ℕ} (x : Fin k → ℝ) {i : ℕ} (h : k < i) : cutPt x i = 1 := by
  unfold cutPt; rw [dif_neg (by omega), dif_neg (by omega)]

lemma cutPt_succ_le {k : ℕ} (x : CutVec k) (i : ℕ) : cutPt x.1 i ≤ cutPt x.1 (i + 1) := by
  obtain ⟨hmono, hmem⟩ := x.2
  unfold cutPt
  rw [dif_neg (Nat.succ_ne_zero i)]
  by_cases h0 : i = 0
  · subst h0; simp only [dite_true]
    split_ifs with h
    · exact (hmem _).1
    · norm_num
  · rw [dif_neg h0]
    by_cases hi : i + 1 ≤ k
    · rw [dif_pos hi, dif_pos (by omega)]
      apply hmono
      simp only [Fin.mk_le_mk]; omega
    · rw [dif_neg hi]
      split_ifs with h
      · exact (hmem _).2
      · rfl

lemma cutPt_mono {k : ℕ} (x : CutVec k) : Monotone (cutPt x.1) :=
  monotone_nat_of_le_succ (cutPt_succ_le x)

lemma cutPt_mem {k : ℕ} (x : CutVec k) (i : ℕ) : cutPt x.1 i ∈ Icc (0 : ℝ) 1 := by
  unfold cutPt
  split_ifs
  · simp
  · exact x.2.2 _
  · simp

/-- The alternating piece is a.e. equal to the union of half-open intervals. -/
lemma altPiece_ae_eq {k : ℕ} (x : CutVec k) (j : Fin 2) :
    (altPiece x.1 j : Set ℝ) =ᵐ[volume]
      (⋃ i ∈ (Finset.range (k + 1)).filter (fun i => i % 2 = (j : ℕ)),
        Ioc (cutPt x.1 i) (cutPt x.1 (i + 1)) : Set ℝ) := by
  have hfin : (⋃ i ∈ Finset.range (k + 2), ({cutPt x.1 i} : Set ℝ)).Countable :=
    Set.Countable.biUnion (Finset.countable_toSet _) (fun _ _ => countable_singleton _)
  have hnull : volume (⋃ i ∈ Finset.range (k + 2), ({cutPt x.1 i} : Set ℝ)) = 0 :=
    hfin.measure_zero _
  rw [ae_eq_set]
  constructor
  · apply measure_mono_null _ hnull
    intro t ht
    simp only [altPiece, mem_sdiff, mem_iUnion, mem_Icc, Finset.mem_filter, Finset.mem_range,
      mem_Ioc, exists_prop, not_exists, not_and] at ht
    obtain ⟨⟨i, hik, hij, h1, h2⟩, hn⟩ := ht
    simp only [mem_iUnion, mem_singleton_iff, Finset.mem_range, exists_prop]
    refine ⟨i, by omega, ?_⟩
    by_contra hne
    exact hn i ⟨by omega, hij⟩ (lt_of_le_of_ne h1 (Ne.symm hne)) h2
  · apply measure_mono_null _ (measure_empty (μ := volume))
    intro t ht
    simp only [altPiece, mem_sdiff, mem_iUnion, mem_Icc, Finset.mem_filter, Finset.mem_range,
      mem_Ioc, exists_prop, not_exists, not_and] at ht
    obtain ⟨⟨i, ⟨hik, hij⟩, h1, h2⟩, hn⟩ := ht
    exact absurd (hn i (by omega) hij h1.le) (not_not.2 h2)

lemma pairwise_disjoint_Ioc {k : ℕ} (x : CutVec k) (s : Finset ℕ) :
    (s : Set ℕ).PairwiseDisjoint (fun i => Ioc (cutPt x.1 i) (cutPt x.1 (i + 1))) := by
  intro i _ i' _ hii'
  rcases lt_or_gt_of_ne hii' with h | h
  · exact Set.Ioc_disjoint_Ioc_of_le (cutPt_mono x (by omega))
  · exact (Set.Ioc_disjoint_Ioc_of_le (cutPt_mono x (by omega))).symm

/-- Integral of an integrable-on-`[0,1]` function over a bin of the alternating partition. -/
lemma integral_altPiece {k : ℕ} (x : CutVec k) (j : Fin 2) (v : ℝ → ℝ)
    (hv : IntegrableOn v (Icc (0 : ℝ) 1)) :
    ∫ t in altPiece x.1 j, v t =
      ∑ i ∈ (Finset.range (k + 1)).filter (fun i => i % 2 = (j : ℕ)),
        ∫ t in cutPt x.1 i..cutPt x.1 (i + 1), v t := by
  rw [setIntegral_congr_set (altPiece_ae_eq x j)]
  rw [integral_biUnion_finset _ (fun i _ => measurableSet_Ioc) (pairwise_disjoint_Ioc x _)]
  · apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_of_le (cutPt_succ_le x i)]
  · intro i _
    apply hv.mono_set
    intro t ht
    exact ⟨le_trans (cutPt_mem x i).1 ht.1.le, le_trans ht.2 (cutPt_mem x (i + 1)).2⟩

lemma intervalIntegrable_cut {k : ℕ} (x : CutVec k) (v : ℝ → ℝ)
    (hv : IntegrableOn v (Icc (0 : ℝ) 1)) (i : ℕ) :
    IntervalIntegrable v volume (cutPt x.1 i) (cutPt x.1 (i + 1)) := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (cutPt_succ_le x i)]
  apply hv.mono_set
  exact Icc_subset_Icc (cutPt_mem x i).1 (cutPt_mem x (i + 1)).2

/-- The two bins of the alternating partition split the integral over `[0,1]`. -/
lemma integral_altPiece_add {k : ℕ} (x : CutVec k) (v : ℝ → ℝ)
    (hv : IntegrableOn v (Icc (0 : ℝ) 1)) :
    (∫ t in altPiece x.1 0, v t) + (∫ t in altPiece x.1 1, v t) =
      ∫ t in Icc (0 : ℝ) 1, v t := by
  rw [integral_altPiece x 0 v hv, integral_altPiece x 1 v hv]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (k + 1))
    (fun i => i % 2 = ((0 : Fin 2) : ℕ)) (fun i => ∫ t in cutPt x.1 i..cutPt x.1 (i + 1), v t)
  have hfilt : (Finset.range (k + 1)).filter (fun i => ¬ i % 2 = ((0 : Fin 2) : ℕ)) =
      (Finset.range (k + 1)).filter (fun i => i % 2 = ((1 : Fin 2) : ℕ)) := by
    apply Finset.filter_congr
    intro i _
    simp only [Fin.val_zero, Fin.val_one]
    omega
  rw [hfilt] at hsplit
  rw [hsplit, intervalIntegral.sum_integral_adjacent_intervals
    (fun i _ => intervalIntegrable_cut x v hv i)]
  rw [cutPt_zero, cutPt_of_gt _ (by omega), intervalIntegral.integral_of_le zero_le_one,
    integral_Icc_eq_integral_Ioc]

lemma pieceValue_add {k : ℕ} (x : CutVec k) (v : ℝ → ℝ)
    (hv : IntegrableOn v (Icc (0 : ℝ) 1)) :
    pieceValue v (altPiece x.1 0) + pieceValue v (altPiece x.1 1) =
      ∫ t in Icc (0 : ℝ) 1, v t :=
  integral_altPiece_add x v hv

lemma altPiece_subset {k : ℕ} (x : CutVec k) (j : Fin 2) :
    altPiece x.1 j ⊆ Icc (0 : ℝ) 1 := by
  intro t ht
  simp only [altPiece, mem_iUnion, mem_Icc] at ht
  obtain ⟨i, _, _, h1, h2⟩ := ht
  exact ⟨le_trans (cutPt_mem x i).1 h1, le_trans h2 (cutPt_mem x (i + 1)).2⟩

lemma altPiece_measurable {k : ℕ} (x : CutVec k) (j : Fin 2) :
    MeasurableSet (altPiece x.1 j) := by
  unfold altPiece
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _ => measurableSet_Icc

end Aux

end DuelingMultiPieces

namespace DuelingMultiPieces

open MeasureTheory Set

namespace Aux

/-! ### Counting parities -/

lemma card_even_range (n : ℕ) :
    ((Finset.range n).filter (fun i => i % 2 = 0)).card = (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), ih]; omega
    · rw [ih]; omega

lemma card_odd_range (n : ℕ) :
    ((Finset.range n).filter (fun i => i % 2 = 1)).card = n / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), ih]; omega
    · rw [ih]; omega

/-! ### Geometry of the spiked construction -/

lemma half_cast (k : ℕ) (hk : 2 ≤ k) : (1 : ℝ) ≤ ((k / 2 : ℕ) : ℝ) := by
  exact_mod_cast (show 1 ≤ k / 2 by omega)

lemma highLen_pos (k : ℕ) : 0 < highLen k := by
  unfold highLen; positivity

lemma numHigh_mul_highLen (k : ℕ) :
    (numHigh k : ℝ) * highLen k = (2 * ((k / 2 : ℕ) : ℝ) + 2) / (6 * ((k / 2 : ℕ) : ℝ) + 3) := by
  unfold numHigh highLen
  have : (0 : ℝ) ≤ ((k / 2 : ℕ) : ℝ) := by positivity
  push_cast
  field_simp
  ring

lemma one_sub_numHigh_mul (k : ℕ) :
    1 - (numHigh k : ℝ) * highLen k = (4 * ((k / 2 : ℕ) : ℝ) + 1) / (6 * ((k / 2 : ℕ) : ℝ) + 3) := by
  rw [numHigh_mul_highLen]
  have : (0 : ℝ) ≤ ((k / 2 : ℕ) : ℝ) := by positivity
  field_simp
  ring

lemma lowLen_pos (k : ℕ) (hk : 1 ≤ k) : 0 < lowLen k := by
  unfold lowLen
  rw [one_sub_numHigh_mul]
  have : (0 : ℝ) < ((k + 1) / 2 : ℕ) := by exact_mod_cast (show 0 < (k + 1) / 2 by omega)
  unfold numLow
  positivity

lemma lowValue_eq (k : ℕ) :
    lowValue k = 3 * ((k / 2 : ℕ) : ℝ) / (4 * ((k / 2 : ℕ) : ℝ) + 1) := by
  unfold lowValue
  rw [one_sub_numHigh_mul]
  have h0 : (0 : ℝ) ≤ ((k / 2 : ℕ) : ℝ) := by positivity
  have e : 1 - 3 / 2 * ((numHigh k : ℝ) * highLen k) =
      3 * ((k / 2 : ℕ) : ℝ) / (6 * ((k / 2 : ℕ) : ℝ) + 3) := by
    rw [numHigh_mul_highLen]; field_simp; ring
  rw [e]
  field_simp

lemma lowValue_lt (k : ℕ) : lowValue k < 3 / 4 := by
  rw [lowValue_eq]
  have h0 : (0 : ℝ) ≤ ((k / 2 : ℕ) : ℝ) := by positivity
  rw [div_lt_iff₀ (by positivity)]
  linarith

lemma lowValue_gt (k : ℕ) (hk : 2 ≤ k) : 1 / 2 < lowValue k := by
  rw [lowValue_eq]
  have h1 := half_cast k hk
  rw [lt_div_iff₀ (by positivity)]
  linarith

lemma intervalStart_succ (k i : ℕ) :
    intervalStart k (i + 1) = intervalStart k i + (if i % 2 = 0 then highLen k else lowLen k) := by
  unfold intervalStart
  rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
  · have h1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have h2 : (2 * m + 1) / 2 = m := by omega
    have h3 : (2 * m + 1) / 2 = m := by omega
    have h4 : 2 * m / 2 = m := by omega
    rw [if_pos (by omega)]
    simp only [h1, h2, h4]
    push_cast; ring
  · have h1 : (2 * m + 1 + 1 + 1) / 2 = m + 1 := by omega
    have h2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have h3 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have h4 : (2 * m + 1) / 2 = m := by omega
    rw [if_neg (by omega), h1, h2, h4]
    push_cast; ring

lemma intervalStart_zero (k : ℕ) : intervalStart k 0 = 0 := by simp [intervalStart]

lemma intervalStart_last (k : ℕ) (hk : 1 ≤ k) : intervalStart k (k + 1) = 1 := by
  have hL : (numLow k : ℝ) ≠ 0 := by
    unfold numLow; exact_mod_cast (show (k + 1) / 2 ≠ 0 by omega)
  have key : (numHigh k : ℝ) * highLen k + (numLow k : ℝ) * lowLen k = 1 := by
    unfold lowLen; field_simp; ring
  unfold intervalStart
  rw [← key]
  unfold numHigh numLow
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have h1 : (2 * m + 1 + 1) / 2 = 2 * m / 2 + 1 := by omega
    have h2 : (2 * m + 1) / 2 = (2 * m + 1) / 2 := rfl
    rw [h1]
    all_goals (push_cast; ring)
  · have h1 : (2 * m + 1 + 1 + 1) / 2 = (2 * m + 1) / 2 + 1 := by omega
    rw [h1]
    all_goals (push_cast; ring)

lemma intervalStart_strictMono (k : ℕ) (hk : 1 ≤ k) : StrictMono (intervalStart k) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [intervalStart_succ]
  split_ifs
  · linarith [highLen_pos k]
  · linarith [lowLen_pos k hk]

lemma intervalStart_mono (k : ℕ) (hk : 1 ≤ k) : Monotone (intervalStart k) :=
  (intervalStart_strictMono k hk).monotone

lemma intervalStart_mem (k : ℕ) (hk : 1 ≤ k) (i : ℕ) (hi : i ≤ k + 1) :
    intervalStart k i ∈ Icc (0 : ℝ) 1 := by
  constructor
  · rw [← intervalStart_zero k]; exact intervalStart_mono k hk (Nat.zero_le _)
  · rw [← intervalStart_last k hk]; exact intervalStart_mono k hk hi

/-- On `[s_i, s_{i+1})`, `x` is in the high region iff `i` is even. -/
lemma inHigh_iff (k : ℕ) (hk : 1 ≤ k) (i : ℕ) (hi : i ≤ k) (x : ℝ)
    (hx1 : intervalStart k i ≤ x) (hx2 : x < intervalStart k (i + 1)) :
    InHigh k x ↔ i % 2 = 0 := by
  constructor
  · rintro ⟨i', hi', hev, h1, h2⟩
    have h2' : x < intervalStart k (i' + 1) := by
      rw [intervalStart_succ, if_pos hev]; exact h2
    have hsm := intervalStart_strictMono k hk
    have : i = i' := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := hsm.monotone (show i + 1 ≤ i' by omega); linarith
      · have := hsm.monotone (show i' + 1 ≤ i by omega); linarith
    subst this; exact hev
  · intro hev
    refine ⟨i, hi, hev, hx1, ?_⟩
    rw [intervalStart_succ, if_pos hev] at hx2; exact hx2

lemma sigma0_eq (k : ℕ) (hk : 1 ≤ k) (i : ℕ) (hi : i ≤ k) (x : ℝ)
    (hx1 : intervalStart k i ≤ x) (hx2 : x < intervalStart k (i + 1)) :
    sigma0 k x = if i % 2 = 0 then 3 / 2 else lowValue k := by
  unfold sigma0
  by_cases h : i % 2 = 0
  · rw [if_pos ((inHigh_iff k hk i hi x hx1 hx2).2 h), if_pos h]
  · rw [if_neg (fun h' => h ((inHigh_iff k hk i hi x hx1 hx2).1 h')), if_neg h]

/-- Interval integral of a function that is constant on `(a, b)`. -/
lemma integral_const_on_Ioo (f : ℝ → ℝ) (a b c : ℝ) (hab : a ≤ b)
    (hf : ∀ x, a < x → x < b → f x = c) : ∫ t in a..b, f t = c * (b - a) := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo (g := fun _ => c)
      (fun x hx => hf x hx.1 hx.2)]
  simp [hab, mul_comm]

/-- Interval integral of a function that is constant on `[a, b)`. -/
lemma integral_const_on_Ico (f : ℝ → ℝ) (a b c : ℝ) (hab : a ≤ b)
    (hf : ∀ x, a ≤ x → x < b → f x = c) : ∫ t in a..b, f t = c * (b - a) :=
  integral_const_on_Ioo f a b c hab (fun x h1 h2 => hf x h1.le h2)

lemma integral_sigma0_piece (k : ℕ) (hk : 1 ≤ k) (i : ℕ) (hi : i ≤ k) (a b : ℝ)
    (ha : intervalStart k i ≤ a) (hab : a ≤ b) (hb : b ≤ intervalStart k (i + 1)) :
    ∫ t in a..b, sigma0 k t = (if i % 2 = 0 then 3 / 2 else lowValue k) * (b - a) :=
  integral_const_on_Ico _ a b _ hab
    (fun x hx1 hx2 => sigma0_eq k hk i hi x (ha.trans hx1) (lt_of_lt_of_le hx2 hb))

/-! ### Measurability and integrability -/

lemma measurableSet_inHigh (k : ℕ) : MeasurableSet {x : ℝ | InHigh k x} := by
  have : {x : ℝ | InHigh k x} =
      ⋃ i ∈ (Finset.range (k + 1)).filter (fun i => i % 2 = 0),
        Ico (intervalStart k i) (intervalStart k i + highLen k) := by
    ext x
    simp only [InHigh, mem_ofPred_eq, mem_iUnion, Finset.mem_filter, Finset.mem_range, mem_Ico,
      exists_prop]
    constructor
    · rintro ⟨i, h1, h2, h3, h4⟩; exact ⟨i, ⟨by omega, h2⟩, h3, h4⟩
    · rintro ⟨i, ⟨h1, h2⟩, h3, h4⟩; exact ⟨i, by omega, h2, h3, h4⟩
  rw [this]
  exact Finset.measurableSet_biUnion _ (fun _ _ => measurableSet_Ico)

lemma measurable_sigma0 (k : ℕ) : Measurable (sigma0 k) := by
  unfold sigma0
  exact Measurable.ite (measurableSet_inHigh k) measurable_const measurable_const

lemma measurable_sigmaSpike (k : ℕ) (w z : ℝ) : Measurable (sigmaSpike k w z) := by
  unfold sigmaSpike
  have hm : Measurable (fun x : ℝ => x / highLen k) := measurable_id.div_const _
  refine Measurable.ite ?_ measurable_const (Measurable.ite ?_ measurable_const
    (measurable_sigma0 k))
  · exact (measurableSet_Ioi.preimage hm).inter (measurableSet_Iic.preimage hm)
  · exact (measurableSet_Ioi.preimage hm).inter (measurableSet_Iio.preimage hm)

lemma integrableOn_of_bdd (f : ℝ → ℝ) (hf : Measurable f) (M : ℝ) (hM : ∀ x, |f x| ≤ M) :
    IntegrableOn f (Icc (0 : ℝ) 1) := by
  refine Measure.integrableOn_of_bounded (M := M) (by simp) hf.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact hM x)

lemma abs_sigma0_le (k : ℕ) (x : ℝ) : |sigma0 k x| ≤ 2 := by
  have h1 := lowValue_lt k
  have h2 : 0 ≤ lowValue k := by rw [lowValue_eq]; positivity
  unfold sigma0
  split_ifs
  · norm_num [abs_of_pos]
  · rw [abs_of_nonneg h2]; linarith

lemma abs_sigmaSpike_le (k : ℕ) (w z x : ℝ) : |sigmaSpike k w z x| ≤ 2 := by
  unfold sigmaSpike
  split_ifs
  · norm_num
  · norm_num
  · exact abs_sigma0_le k x

lemma integrableOn_sigma0 (k : ℕ) : IntegrableOn (sigma0 k) (Icc (0 : ℝ) 1) :=
  integrableOn_of_bdd _ (measurable_sigma0 k) 2 (abs_sigma0_le k)

lemma integrableOn_sigmaSpike (k : ℕ) (w z : ℝ) :
    IntegrableOn (sigmaSpike k w z) (Icc (0 : ℝ) 1) :=
  integrableOn_of_bdd _ (measurable_sigmaSpike k w z) 2 (abs_sigmaSpike_le k w z)

lemma intervalIntegrable_of_bdd (f : ℝ → ℝ) (hf : Measurable f) (M : ℝ) (hM : ∀ x, |f x| ≤ M)
    (a b : ℝ) : IntervalIntegrable f volume a b := by
  refine (intervalIntegrable_iff).2 ?_
  refine Measure.integrableOn_of_bounded (M := M) ?_ hf.aestronglyMeasurable ?_
  · exact (measure_mono Set.uIoc_subset_uIcc).trans_lt (by simp) |>.ne
  · exact Filter.Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact hM x)

lemma ii_sigma0 (k : ℕ) (a b : ℝ) : IntervalIntegrable (sigma0 k) volume a b :=
  intervalIntegrable_of_bdd _ (measurable_sigma0 k) 2 (abs_sigma0_le k) a b

lemma ii_sigmaSpike (k : ℕ) (w z a b : ℝ) : IntervalIntegrable (sigmaSpike k w z) volume a b :=
  intervalIntegrable_of_bdd _ (measurable_sigmaSpike k w z) 2 (abs_sigmaSpike_le k w z) a b

/-! ### Total value -/

lemma sum_parity (n : ℕ) (A B : ℝ) :
    ∑ i ∈ Finset.range n, (if i % 2 = 0 then A else B) = ((n + 1) / 2 : ℕ) * A + (n / 2 : ℕ) * B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : n % 2 = 0
    · rw [if_pos h]
      have h1 : (n + 1 + 1) / 2 = (n + 1) / 2 + 1 := by omega
      have h2 : (n + 1) / 2 = n / 2 := by omega
      rw [h1, h2]; push_cast; ring
    · rw [if_neg h]
      have h1 : (n + 1 + 1) / 2 = (n + 1) / 2 := by omega
      have h2 : (n + 1) / 2 = n / 2 + 1 := by omega
      rw [h1, h2]; push_cast; ring

lemma integral_sigma0_total (k : ℕ) (hk : 1 ≤ k) : ∫ t in (0 : ℝ)..1, sigma0 k t = 1 := by
  have hse : ∫ t in (0 : ℝ)..1, sigma0 k t =
      ∫ t in intervalStart k 0..intervalStart k (k + 1), sigma0 k t := by
    rw [intervalStart_zero, intervalStart_last k hk]
  rw [hse, ← intervalIntegral.sum_integral_adjacent_intervals (fun i _ => ii_sigma0 k _ _)]
  have : ∀ i ∈ Finset.range (k + 1), ∫ t in intervalStart k i..intervalStart k (i + 1), sigma0 k t
      = if i % 2 = 0 then 3 / 2 * highLen k else lowValue k * lowLen k := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [integral_sigma0_piece k hk i (by omega) _ _ le_rfl
      ((intervalStart_mono k hk) (Nat.le_succ i)) le_rfl, intervalStart_succ]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl this, sum_parity]
  have hk2 : (k + 1 + 1) / 2 = k / 2 + 1 := by omega
  rw [hk2]
  have hL : (1 : ℝ) - (numHigh k : ℝ) * highLen k ≠ 0 := by
    rw [one_sub_numHigh_mul]; positivity
  have hnL : (((k + 1) / 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show (k + 1) / 2 ≠ 0 by omega)
  unfold lowValue lowLen numLow
  unfold numHigh at hL ⊢
  field_simp
  push_cast
  ring

lemma integral_Icc_eq_interval (f : ℝ → ℝ) :
    ∫ t in Icc (0 : ℝ) 1, f t = ∫ t in (0 : ℝ)..1, f t := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

lemma highLen_lower (k : ℕ) (hk : 2 ≤ k) : 4 / (9 * (k : ℝ)) ≤ highLen k := by
  unfold highLen
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hm : (((k / 2 : ℕ) : ℝ)) * 2 ≤ k := by exact_mod_cast (Nat.div_mul_le_self k 2)
  have h0 : (0 : ℝ) ≤ ((k / 2 : ℕ) : ℝ) := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma highLen_le (k : ℕ) (hk : 2 ≤ k) : highLen k ≤ 2 / 9 := by
  unfold highLen
  have := half_cast k hk
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

end Aux

end DuelingMultiPieces

namespace DuelingMultiPieces

open MeasureTheory Set

namespace Aux

/-- A cut vector from a monotone sequence `c` with `c 0 = 0`, `c (k+1) = 1`. -/
def mkCut (k : ℕ) (c : ℕ → ℝ) (hc : Monotone c) (h0 : c 0 = 0) (h1 : c (k + 1) = 1) :
    CutVec k :=
  ⟨fun m => c (m + 1), fun m m' h => hc (by simp only [Fin.le_def] at h; omega),
    fun m => ⟨by rw [← h0]; exact hc (Nat.zero_le _), by rw [← h1]; exact hc (by omega)⟩⟩

lemma cutPt_mkCut (k : ℕ) (c : ℕ → ℝ) (hc : Monotone c) (h0 : c 0 = 0) (h1 : c (k + 1) = 1)
    (i : ℕ) (hi : i ≤ k + 1) : cutPt (mkCut k c hc h0 h1).1 i = c i := by
  unfold cutPt mkCut
  split_ifs with h h'
  · subst h; exact h0.symm
  · simp only; congr 1; omega
  · have : i = k + 1 := by omega
    subst this; exact h1.symm

/-- Integral over a bin of `mkCut`. -/
lemma integral_mkCut (k : ℕ) (c : ℕ → ℝ) (hc : Monotone c) (h0 : c 0 = 0) (h1 : c (k + 1) = 1)
    (j : Fin 2) (v : ℝ → ℝ) (hv : IntegrableOn v (Icc (0 : ℝ) 1)) :
    pieceValue v (altPiece (mkCut k c hc h0 h1).1 j) =
      ∑ i ∈ Finset.range (k + 1), if i % 2 = (j : ℕ) then ∫ t in c i..c (i + 1), v t else 0 := by
  unfold pieceValue
  rw [integral_altPiece _ j v hv, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [cutPt_mkCut k c hc h0 h1 i (by omega), cutPt_mkCut k c hc h0 h1 (i + 1) (by omega)]

lemma pv_add_rev {k : ℕ} (x : CutVec k) (j : Fin 2) (v : ℝ → ℝ)
    (hv : IntegrableOn v (Icc (0 : ℝ) 1)) :
    pieceValue v (altPiece x.1 j) + pieceValue v (altPiece x.1 j.rev) =
      ∫ t in Icc (0 : ℝ) 1, v t := by
  fin_cases j
  · exact pieceValue_add x v hv
  · rw [add_comm]; exact pieceValue_add x v hv

lemma integrableOn_one : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc (0 : ℝ) 1) :=
  integrableOn_const (by simp) (by simp)

lemma pv_one_add {k : ℕ} (x : CutVec k) (j : Fin 2) :
    pieceValue (fun _ => 1) (altPiece x.1 j) + pieceValue (fun _ => 1) (altPiece x.1 j.rev) = 1 := by
  rw [pv_add_rev x j _ integrableOn_one]; simp

lemma pv_one_nonneg (S : Set ℝ) : 0 ≤ pieceValue (fun _ => 1) S := by
  unfold pieceValue; exact integral_nonneg (fun _ => zero_le_one)

lemma pv_one_le {k : ℕ} (x : CutVec k) (j : Fin 2) :
    pieceValue (fun _ => 1) (altPiece x.1 j) ≤ 1 := by
  have := pv_one_add x j
  have := pv_one_nonneg (altPiece x.1 j.rev)
  linarith

lemma bdd_stack_one (k : ℕ) (vB : ℝ → ℝ) :
    BddAbove {u : ℝ | ∃ (a : (kCutGame k).Act) (j : Fin 2),
      pieceValue vB ((kCutGame k).pieces a j) ≤ pieceValue vB ((kCutGame k).pieces a j.rev) ∧
        u = pieceValue (fun _ => 1) ((kCutGame k).pieces a j)} := by
  refine ⟨1, ?_⟩
  rintro u ⟨a, j, _, rfl⟩
  exact pv_one_le a j

/-- `∫_S v ≤ M ∫_S 1` when `v ≤ M` on `[0,1] ⊇ S`. -/
lemma pv_le_mul {k : ℕ} (x : CutVec k) (j : Fin 2) (v : ℝ → ℝ)
    (hv : IntegrableOn v (Icc (0 : ℝ) 1)) (M : ℝ) (hM : ∀ t ∈ Icc (0 : ℝ) 1, v t ≤ M) :
    pieceValue v (altPiece x.1 j) ≤ M * pieceValue (fun _ => 1) (altPiece x.1 j) := by
  unfold pieceValue
  rw [← integral_const_mul]
  apply setIntegral_mono_on (hv.mono_set (altPiece_subset x j))
    (integrableOn_const (measure_ne_top_of_subset (altPiece_subset x j) (by simp)) (by simp))
    (altPiece_measurable x j)
  intro t ht
  simpa using hM t (altPiece_subset x j ht)

/-- Peel the first three terms of a sum over `range (n + 3)`. -/
lemma sum_range_three (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range (n + 3), f i = f 0 + f 1 + f 2 + ∑ i ∈ Finset.range n, f (i + 3) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
  ring

lemma sigmaSpike_eq_sigma0 (k : ℕ) (w z : ℝ) (hzw : z + w < 1) (t : ℝ) (ht : highLen k ≤ t) :
    sigmaSpike k w z t = sigma0 k t := by
  have hl := highLen_pos k
  have : 1 ≤ t / highLen k := by rw [le_div_iff₀ hl]; linarith
  unfold sigmaSpike
  rw [if_neg (by intro h; linarith [h.2]), if_neg (by intro h; linarith [h.2])]

lemma arith_l9 (w ℓ K : ℝ) (hK : 0 < K) (hw : 0 ≤ w) (hl : 4 / (9 * K) ≤ ℓ) :
    2 / 3 + 4 * w / (27 * K) ≤ 2 / 3 + w * ℓ / 3 := by
  have e : 4 * w / (27 * K) = w * (4 / (9 * K)) / 3 := by field_simp; ring
  have := mul_le_mul_of_nonneg_left hl hw
  rw [e]; linarith

end Aux

open Aux in
theorem lemma_9' (k : ℕ) (hk : 2 ≤ k) :
    stackValue (kCutGame k) (fun _ => 1) (sigma0 k) = 2 / 3 ∧
      ∀ z w : ℝ, z ∈ Icc (5 / 6 : ℝ) (11 / 12) → w ∈ Ioc (0 : ℝ) (1 / 48) →
        2 / 3 + 4 * w / (27 * (k : ℝ)) ≤ stackValue (kCutGame k) (fun _ => 1) (sigmaSpike k w z) := by
  have hk1 : 1 ≤ k := by omega
  have hl := highLen_pos k
  set ℓ := highLen k with hℓ
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have hhalf : ((n + 2) / 2 : ℕ) = n / 2 + 1 := by omega
  -- `(n/2 + 3/2) ℓ = 1/3`
  have hℓeq : ((n / 2 : ℕ) + 3 / 2 : ℝ) * ℓ = 1 / 3 := by
    rw [hℓ]; unfold highLen; rw [hhalf]; push_cast; field_simp; ring
  have htot := integral_sigma0_total (n + 2) hk1
  have hσ0 : ∫ t in Icc (0 : ℝ) 1, sigma0 (n + 2) t = 1 := by
    rw [integral_Icc_eq_interval]; exact htot
  have hstart : ∀ i, intervalStart (n + 2) (i + 1) =
      intervalStart (n + 2) i + (if i % 2 = 0 then ℓ else lowLen (n + 2)) :=
    fun i => intervalStart_succ _ i
  have hs0 := intervalStart_zero (n + 2)
  have hs1 : intervalStart (n + 2) 1 = ℓ := by rw [hstart 0, hs0]; simp
  have hmono := intervalStart_mono (n + 2) hk1
  have hlast := intervalStart_last (n + 2) hk1
  have hLpos := lowLen_pos (n + 2) hk1
  constructor
  · -- the unspiked density
    apply IsGreatest.csSup_eq
    constructor
    · -- the witness: first cut at ℓ/2, others at the interval boundaries
      let c : ℕ → ℝ := fun i => if i = 1 then ℓ / 2 else intervalStart (n + 2) i
      have hc : Monotone c := by
        apply monotone_nat_of_le_succ
        intro i
        simp only [c]
        rcases Nat.lt_trichotomy i 1 with h | h | h
        · have : i = 0 := by omega
          subst this; simp [hs0]; positivity
        · subst h; simp only [if_true, show (1 + 1 = 1) = False by simp, if_false]
          have := hmono (show 1 ≤ 2 by norm_num); rw [hs1] at this; linarith
        · rw [if_neg (by omega), if_neg (by omega)]; exact hmono (Nat.le_succ i)
      have hc0 : c 0 = 0 := by simp [c, hs0]
      have hc1 : c (n + 2 + 1) = 1 := by simp only [c]; rw [if_neg (by omega)]; exact hlast
      refine ⟨mkCut (n + 2) c hc hc0 hc1, 1, ?_, ?_⟩
      · -- Bob is indifferent
        show pieceValue (sigma0 (n + 2)) (altPiece (mkCut (n + 2) c hc hc0 hc1).1 1) ≤
          pieceValue (sigma0 (n + 2)) (altPiece (mkCut (n + 2) c hc hc0 hc1).1 (1 : Fin 2).rev)
        have hsum := pv_add_rev (mkCut (n + 2) c hc hc0 hc1) 1 _ (integrableOn_sigma0 (n + 2))
        rw [hσ0] at hsum
        have h0 : pieceValue (sigma0 (n + 2)) (altPiece (mkCut (n + 2) c hc hc0 hc1).1 0) = 1 / 2 := by
          rw [integral_mkCut _ c hc hc0 hc1 0 _ (integrableOn_sigma0 _), sum_range_three]
          have hterm : ∀ i, i < n → (if (i + 3) % 2 = ((0 : Fin 2) : ℕ) then
              ∫ t in c (i + 3)..c (i + 3 + 1), sigma0 (n + 2) t else 0) =
              if i % 2 = 0 then 0 else 3 / 2 * ℓ := by
            intro i hin
            have e1 : c (i + 3) = intervalStart (n + 2) (i + 3) := by
              simp only [c]; rw [if_neg (by omega)]
            have e2 : c (i + 3 + 1) = intervalStart (n + 2) (i + 3 + 1) := by
              simp only [c]; rw [if_neg (by omega)]
            rw [e1, e2, Fin.val_zero]
            by_cases h1 : i % 2 = 0
            · rw [if_neg (by omega), if_pos h1]
            · rw [if_pos (by omega), if_neg h1]
              rw [integral_sigma0_piece (n + 2) hk1 (i + 3) (by omega) _ _ le_rfl
                (hmono (Nat.le_succ _)) le_rfl, if_pos (by omega), hstart, if_pos (by omega)]; ring
          rw [Finset.sum_congr rfl (fun i hi => hterm i (Finset.mem_range.1 hi)), sum_parity]
          simp only [c, Fin.val_zero]
          norm_num
          rw [hs0, integral_sigma0_piece (n + 2) hk1 0 (by omega) 0 (ℓ / 2) (by rw [hs0])
            (by positivity) (by rw [hs1]; linarith), integral_sigma0_piece (n + 2) hk1 2 (by omega)
            _ _ le_rfl (hmono (Nat.le_succ _)) le_rfl, hstart 2]
          norm_num
          linear_combination (3 / 2 : ℝ) * hℓeq
        have : (1 : Fin 2).rev = 0 := rfl
        rw [this, h0]; rw [this, h0] at hsum; linarith
      · -- Alice's value is 2/3
        show 2 / 3 = pieceValue (fun _ => 1) (altPiece (mkCut (n + 2) c hc hc0 hc1).1 1)
        have hsum := pv_one_add (mkCut (n + 2) c hc hc0 hc1) 0
        have h0 : pieceValue (fun _ => (1 : ℝ)) (altPiece (mkCut (n + 2) c hc hc0 hc1).1 0) = 1 / 3 := by
          rw [integral_mkCut _ c hc hc0 hc1 0 _ integrableOn_one, sum_range_three]
          have hterm : ∀ i, (if (i + 3) % 2 = ((0 : Fin 2) : ℕ) then
              ∫ t in c (i + 3)..c (i + 3 + 1), (1 : ℝ) else 0) =
              if i % 2 = 0 then 0 else ℓ := by
            intro i
            have e1 : c (i + 3) = intervalStart (n + 2) (i + 3) := by
              simp only [c]; rw [if_neg (by omega)]
            have e2 : c (i + 3 + 1) = intervalStart (n + 2) (i + 3 + 1) := by
              simp only [c]; rw [if_neg (by omega)]
            rw [e1, e2, Fin.val_zero]
            by_cases h1 : i % 2 = 0
            · rw [if_neg (by omega), if_pos h1]
            · rw [if_pos (by omega), if_neg h1]
              simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
              rw [hstart, if_pos (by omega)]; ring
          rw [Finset.sum_congr rfl (fun i _ => hterm i), sum_parity]
          simp only [c, Fin.val_zero]
          norm_num
          rw [hstart 2, hs0]; norm_num
          linear_combination hℓeq
        have : (0 : Fin 2).rev = 1 := rfl
        rw [this, h0] at hsum; linarith
    · -- upper bound
      rintro u ⟨x, j, hj, rfl⟩
      show pieceValue (fun _ => 1) (altPiece x.1 j) ≤ 2 / 3
      have hs := pv_add_rev x j _ (integrableOn_sigma0 (n + 2))
      rw [hσ0] at hs
      have h1 := pv_one_add x j
      have h2 := pv_le_mul x j.rev _ (integrableOn_sigma0 (n + 2)) (3 / 2) (fun t _ => by
        have := lowValue_lt (n + 2)
        unfold sigma0; split_ifs <;> linarith)
      have hj' : pieceValue (sigma0 (n + 2)) (altPiece x.1 j) ≤
          pieceValue (sigma0 (n + 2)) (altPiece x.1 j.rev) := hj
      linarith
  · -- the spiked density
    rintro z w ⟨hz1, hz2⟩ ⟨hw1, hw2⟩
    have hzw : z + w < 1 := by linarith
    set rem := (z - 1 / 2 + w / 3) * ℓ with hrem
    have hrem0 : 0 ≤ rem := by rw [hrem]; apply mul_nonneg _ hl.le; linarith
    have hremℓ : rem ≤ ℓ := by
      rw [hrem]; nlinarith
    have hs2 : intervalStart (n + 2) 2 = ℓ + lowLen (n + 2) := by
      rw [hstart 1, hs1]; simp
    have hs3 : intervalStart (n + 2) 3 = intervalStart (n + 2) 2 + ℓ := by
      rw [hstart 2]; simp
    let c : ℕ → ℝ := fun i => if i = 1 then z * ℓ else if i = 2 then intervalStart (n + 2) 2 + rem
      else intervalStart (n + 2) i
    have hc : Monotone c := by
      have cv0 : c 0 = 0 := by simp [c, hs0]
      have cv1 : c 1 = z * ℓ := by simp [c]
      have cv2 : c 2 = intervalStart (n + 2) 2 + rem := by simp [c]
      have cv3 : ∀ i, 3 ≤ i → c i = intervalStart (n + 2) i := by
        intro i hi; simp only [c]; rw [if_neg (by omega), if_neg (by omega)]
      apply monotone_nat_of_le_succ
      intro i
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with h | h | h | h
      · subst h; rw [cv0, cv1]; positivity
      · subst h; rw [cv1, cv2, hs2]; nlinarith
      · subst h; rw [cv2, cv3 3 le_rfl, hs3]; linarith
      · rw [cv3 i h, cv3 (i + 1) (by omega)]; exact hmono (Nat.le_succ i)
    have hc0 : c 0 = 0 := by simp [c, hs0]
    have hc1 : c (n + 2 + 1) = 1 := by
      simp only [c]; rw [if_neg (by omega), if_neg (by omega)]; exact hlast
    set x := mkCut (n + 2) c hc hc0 hc1
    have hint := integrableOn_sigmaSpike (n + 2) w z
    -- σSpike on the first high interval
    have hfirst : ∫ t in (0 : ℝ)..z * ℓ, sigmaSpike (n + 2) w z t = 3 / 2 * z * ℓ + w * ℓ / 2 := by
      have hzw0 : 0 ≤ (z - w) * ℓ := by apply mul_nonneg _ hl.le; linarith
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := (z - w) * ℓ)
        (ii_sigmaSpike _ _ _ _ _) (ii_sigmaSpike _ _ _ _ _)]
      rw [integral_const_on_Ioo _ 0 ((z - w) * ℓ) (3 / 2) hzw0 (fun t h1 h2 => by
        have : t / ℓ < z - w := by rw [div_lt_iff₀ hl]; linarith
        unfold sigmaSpike
        rw [if_neg (by intro h; linarith [h.1]), if_neg (by intro h; linarith [h.1])]
        rw [sigma0_eq (n + 2) hk1 0 (by omega) t (by rw [hs0]; linarith)
          (by rw [hs1]; nlinarith)]; simp)]
      rw [integral_const_on_Ioo _ ((z - w) * ℓ) (z * ℓ) 2 (by nlinarith) (fun t h1 h2 => by
        have : z - w < t / ℓ := by rw [lt_div_iff₀ hl]; linarith
        have : t / ℓ ≤ z := by rw [div_le_iff₀ hl]; linarith
        unfold sigmaSpike; rw [if_pos ⟨by assumption, by assumption⟩])]
      ring
    have hfirst' : ∫ t in (0 : ℝ)..ℓ, sigmaSpike (n + 2) w z t = 3 / 2 * ℓ := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := z * ℓ)
        (ii_sigmaSpike _ _ _ _ _) (ii_sigmaSpike _ _ _ _ _), hfirst]
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := (z + w) * ℓ)
        (ii_sigmaSpike _ _ _ _ _) (ii_sigmaSpike _ _ _ _ _)]
      rw [integral_const_on_Ioo _ (z * ℓ) ((z + w) * ℓ) 1 (by nlinarith) (fun t h1 h2 => by
        have : z < t / ℓ := by rw [lt_div_iff₀ hl]; linarith
        have : t / ℓ < z + w := by rw [div_lt_iff₀ hl]; linarith
        unfold sigmaSpike
        rw [if_neg (by intro h; linarith [h.2]), if_pos ⟨by assumption, by assumption⟩])]
      rw [integral_const_on_Ioo _ ((z + w) * ℓ) ℓ (3 / 2) (by nlinarith) (fun t h1 h2 => by
        have : z + w < t / ℓ := by rw [lt_div_iff₀ hl]; linarith
        unfold sigmaSpike
        rw [if_neg (by intro h; linarith [h.2]), if_neg (by intro h; linarith [h.2])]
        rw [sigma0_eq (n + 2) hk1 0 (by omega) t (by rw [hs0]; nlinarith)
          (by rw [hs1]; linarith)]; simp)]
      ring
    -- total value of σSpike is 1
    have htotS : ∫ t in Icc (0 : ℝ) 1, sigmaSpike (n + 2) w z t = 1 := by
      rw [integral_Icc_eq_interval, ← intervalIntegral.integral_add_adjacent_intervals (b := ℓ)
        (ii_sigmaSpike _ _ _ _ _) (ii_sigmaSpike _ _ _ _ _), hfirst']
      have hrest : ∫ t in ℓ..1, sigmaSpike (n + 2) w z t = ∫ t in ℓ..1, sigma0 (n + 2) t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by linarith [highLen_le (n + 2) hk])] at ht
        exact sigmaSpike_eq_sigma0 _ w z hzw t ht.1
      have h0ℓ : ∫ t in (0 : ℝ)..ℓ, sigma0 (n + 2) t = 3 / 2 * ℓ := by
        rw [integral_sigma0_piece (n + 2) hk1 0 (by omega) 0 ℓ (by rw [hs0]) hl.le
          (by rw [hs1])]; simp
      rw [hrest]
      have := intervalIntegral.integral_add_adjacent_intervals (b := ℓ)
        (ii_sigma0 (n + 2) 0 ℓ) (ii_sigma0 (n + 2) ℓ 1)
      rw [htot, h0ℓ] at this
      linarith
    -- Bob's value of bin 0
    have hB0 : pieceValue (sigmaSpike (n + 2) w z) (altPiece x.1 0) = 1 / 2 := by
      rw [integral_mkCut _ c hc hc0 hc1 0 _ hint, sum_range_three]
      have hterm : ∀ i, i < n → (if (i + 3) % 2 = ((0 : Fin 2) : ℕ) then
          ∫ t in c (i + 3)..c (i + 3 + 1), sigmaSpike (n + 2) w z t else 0) =
          if i % 2 = 0 then 0 else 3 / 2 * ℓ := by
        intro i hin
        have e1 : c (i + 3) = intervalStart (n + 2) (i + 3) := by
          simp only [c]; rw [if_neg (by omega), if_neg (by omega)]
        have e2 : c (i + 3 + 1) = intervalStart (n + 2) (i + 3 + 1) := by
          simp only [c]; rw [if_neg (by omega), if_neg (by omega)]
        rw [e1, e2, Fin.val_zero]
        by_cases h1 : i % 2 = 0
        · rw [if_neg (by omega), if_pos h1]
        · rw [if_pos (by omega), if_neg h1]
          have hge : ℓ ≤ intervalStart (n + 2) (i + 3) := by
            rw [← hs1]; exact hmono (by omega)
          rw [intervalIntegral.integral_congr (g := sigma0 (n + 2)) (fun t ht => by
            rw [Set.uIcc_of_le (hmono (Nat.le_succ _))] at ht
            exact sigmaSpike_eq_sigma0 _ w z hzw t (hge.trans ht.1))]
          rw [integral_sigma0_piece (n + 2) hk1 (i + 3) (by omega) _ _ le_rfl
            (hmono (Nat.le_succ _)) le_rfl, if_pos (by omega), hstart, if_pos (by omega)]; ring
      rw [Finset.sum_congr rfl (fun i hi => hterm i (Finset.mem_range.1 hi)), sum_parity]
      simp only [c, Fin.val_zero]
      norm_num
      rw [hs0, hfirst]
      have hge : ℓ ≤ intervalStart (n + 2) 2 + rem := by rw [hs2]; linarith
      rw [intervalIntegral.integral_congr (g := sigma0 (n + 2)) (fun t ht => by
        rw [Set.uIcc_of_le (by rw [hs3]; linarith)] at ht
        exact sigmaSpike_eq_sigma0 _ w z hzw t (hge.trans ht.1))]
      rw [integral_sigma0_piece (n + 2) hk1 2 (by omega) _ _ (by linarith)
        (by rw [hs3]; linarith) (by rw [hs3]), hs3]
      norm_num
      rw [hrem]
      linear_combination (3 / 2 : ℝ) * hℓeq
    -- Alice's value of bin 1
    have hA0 : pieceValue (fun _ => (1 : ℝ)) (altPiece x.1 0) = 1 / 3 - w * ℓ / 3 := by
      rw [integral_mkCut _ c hc hc0 hc1 0 _ integrableOn_one, sum_range_three]
      have hterm : ∀ i, (if (i + 3) % 2 = ((0 : Fin 2) : ℕ) then
          ∫ t in c (i + 3)..c (i + 3 + 1), (1 : ℝ) else 0) =
          if i % 2 = 0 then 0 else ℓ := by
        intro i
        have e1 : c (i + 3) = intervalStart (n + 2) (i + 3) := by
          simp only [c]; rw [if_neg (by omega), if_neg (by omega)]
        have e2 : c (i + 3 + 1) = intervalStart (n + 2) (i + 3 + 1) := by
          simp only [c]; rw [if_neg (by omega), if_neg (by omega)]
        rw [e1, e2, Fin.val_zero]
        by_cases h1 : i % 2 = 0
        · rw [if_neg (by omega), if_pos h1]
        · rw [if_pos (by omega), if_neg h1]
          simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
          rw [hstart, if_pos (by omega)]; ring
      rw [Finset.sum_congr rfl (fun i _ => hterm i), sum_parity]
      simp only [c, Fin.val_zero]
      norm_num
      rw [hs3, hrem, hs0]
      linear_combination hℓeq
    have hmem : 2 / 3 + w * ℓ / 3 ∈ {u : ℝ | ∃ (a : (kCutGame (n + 2)).Act) (j : Fin 2),
        pieceValue (sigmaSpike (n + 2) w z) ((kCutGame (n + 2)).pieces a j) ≤
          pieceValue (sigmaSpike (n + 2) w z) ((kCutGame (n + 2)).pieces a j.rev) ∧
        u = pieceValue (fun _ => 1) ((kCutGame (n + 2)).pieces a j)} := by
      refine ⟨x, 1, ?_, ?_⟩
      · show pieceValue (sigmaSpike (n + 2) w z) (altPiece x.1 1) ≤
          pieceValue (sigmaSpike (n + 2) w z) (altPiece x.1 (1 : Fin 2).rev)
        have hsum := pv_add_rev x 0 _ hint
        rw [htotS, hB0] at hsum
        have : (0 : Fin 2).rev = 1 := rfl
        have h1' : (1 : Fin 2).rev = 0 := rfl
        rw [this] at hsum; rw [h1', hB0]; linarith
      · show 2 / 3 + w * ℓ / 3 = pieceValue (fun _ => 1) (altPiece x.1 1)
        have hsum := pv_one_add x 0
        have e : (0 : Fin 2).rev = 1 := rfl
        rw [e] at hsum
        rw [hA0] at hsum
        have : pieceValue (fun _ => (1 : ℝ)) (altPiece x.1 1) = 2 / 3 + w * ℓ / 3 := by
          linear_combination hsum
        exact this.symm
    have hle := le_csSup (bdd_stack_one (n + 2) (sigmaSpike (n + 2) w z)) hmem
    have hlow := highLen_lower (n + 2) hk
    have key := arith_l9 w ℓ ((n + 2 : ℕ) : ℝ) (by positivity) hw1.le hlow
    refine key.trans ?_
    unfold stackValue
    exact hle

end DuelingMultiPieces

open DuelingMultiPieces MeasureTheory Set in
theorem solution (k : ℕ) (hk : 2 ≤ k) :
    stackValue (kCutGame k) (fun _ => 1) (sigma0 k) = 2 / 3 ∧
      ∀ z w : ℝ, z ∈ Icc (5 / 6 : ℝ) (11 / 12) → w ∈ Ioc (0 : ℝ) (1 / 48) →
        2 / 3 + 4 * w / (27 * (k : ℝ)) ≤ stackValue (kCutGame k) (fun _ => 1) (sigmaSpike k w z) :=
  lemma_9' k hk
