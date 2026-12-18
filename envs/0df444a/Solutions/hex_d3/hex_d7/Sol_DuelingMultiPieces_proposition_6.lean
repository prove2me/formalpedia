-- Prove2me | solution 1 for DuelingMultiPieces.proposition_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T00:55:15.343582+00:00
-- url     : https://prove2.me/submissions/7b52fd7a-2019-471f-8e1a-1bd65fb9d011

import Mathlib
import Definitions.hex_d9.hex_0f.Def_DuelingMultiPieces_Model
import Definitions.hex_1f.hex_97.Def_DuelingMultiPieces_RepeatedGame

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

/-! ### Densities: interval values -/

/-- `V(a,b) = ∫_a^b v`. -/
noncomputable def ival (v : ℝ → ℝ) (a b : ℝ) : ℝ := ∫ t in a..b, v t

section Dens

variable {δ Δ : ℝ} {v : ℝ → ℝ}

lemma dens_ii (hv : IsDensity δ Δ v) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable v volume a b := by
  apply (hv.1.mono_set _).intervalIntegrable
  exact uIcc_subset_Icc ha hb

lemma ival_add (hv : IsDensity δ Δ v) {a b c : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) : ival v a b + ival v b c = ival v a c :=
  intervalIntegral.integral_add_adjacent_intervals (dens_ii hv ha hb) (dens_ii hv hb hc)

lemma ival_lower (hv : IsDensity δ Δ v) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) : δ * (b - a) ≤ ival v a b := by
  unfold ival
  have : ∫ t in a..b, δ = δ * (b - a) := by simp [mul_comm]
  rw [← this]
  apply intervalIntegral.integral_mono_on hab (by simp) (dens_ii hv ha hb)
  intro t ht
  exact (hv.2.1 t ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩).1

lemma ival_upper (hv : IsDensity δ Δ v) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) : ival v a b ≤ Δ * (b - a) := by
  unfold ival
  have : ∫ t in a..b, Δ = Δ * (b - a) := by simp [mul_comm]
  rw [← this]
  apply intervalIntegral.integral_mono_on hab (dens_ii hv ha hb) (by simp)
  intro t ht
  exact (hv.2.1 t ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩).2

lemma ival_total (hv : IsDensity δ Δ v) : ival v 0 1 = 1 := by
  unfold ival
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact hv.2.2

lemma ival_self (a : ℝ) : ival v a a = 0 := by simp [ival]

lemma dens_delta_le_one (hv : IsDensity δ Δ v) : δ ≤ 1 := by
  have := ival_lower hv (a := 0) (b := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  rw [ival_total hv] at this; linarith

lemma dens_one_le_Delta (hv : IsDensity δ Δ v) : 1 ≤ Δ := by
  have := ival_upper hv (a := 0) (b := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  rw [ival_total hv] at this; linarith

lemma ival_nonneg (hv : IsDensity δ Δ v) (hδ : 0 < δ) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) : 0 ≤ ival v a b := by
  have := ival_lower hv ha hb hab; nlinarith

/-- Strict monotonicity in the right endpoint, quantitative form. -/
lemma ival_mono_right (hv : IsDensity δ Δ v) {a b c : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) (hbc : b ≤ c) :
    ival v a b + δ * (c - b) ≤ ival v a c := by
  rw [← ival_add hv ha hb hc]
  have := ival_lower hv hb hc hbc
  linarith

end Dens

/-! ### Two-cut partitions -/

/-- The 2-cut vector `(a, b)`, clamped into `0 ≤ a ≤ b ≤ 1`. -/
noncomputable def mk2 (a b : ℝ) : CutVec 2 :=
  ⟨![max 0 (min a 1), max (max 0 (min a 1)) (min b 1)], by
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i
      fin_cases i <;> simp⟩

lemma mk2_cutPt (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    cutPt (mk2 a b).1 0 = 0 ∧ cutPt (mk2 a b).1 1 = a ∧ cutPt (mk2 a b).1 2 = b ∧
      cutPt (mk2 a b).1 3 = 1 := by
  refine ⟨cutPt_zero _, ?_, ?_, cutPt_of_gt _ (by norm_num)⟩
  · simp [cutPt, mk2, min_eq_left (hab.trans hb), max_eq_right ha]
  · simp [cutPt, mk2, min_eq_left (hab.trans hb), max_eq_right ha, min_eq_left hb,
      max_eq_right hab]

/-- Values of the two bins of `mk2 a b`. -/
lemma pv_mk2 {δ Δ : ℝ} {v : ℝ → ℝ} (hv : IsDensity δ Δ v) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) :
    pieceValue v (altPiece (mk2 a b).1 1) = ival v a b ∧
      pieceValue v (altPiece (mk2 a b).1 0) = 1 - ival v a b := by
  obtain ⟨h0, h1, h2, h3⟩ := mk2_cutPt a b ha hab hb
  have hs := pieceValue_add (mk2 a b) v hv.1
  rw [hv.2.2] at hs
  have hb1 : pieceValue v (altPiece (mk2 a b).1 1) = ival v a b := by
    unfold pieceValue
    rw [integral_altPiece (mk2 a b) 1 v hv.1]
    have : (Finset.range (2 + 1)).filter (fun i => i % 2 = ((1 : Fin 2) : ℕ)) = {1} := by decide
    rw [this, Finset.sum_singleton, h1, h2]; rfl
  refine ⟨hb1, ?_⟩
  linarith

end Aux

end DuelingMultiPieces

namespace DuelingMultiPieces

open MeasureTheory Set

namespace Aux

/-! ### General facts about densities and the k-cut game -/

/-- A cut vector from a monotone sequence `c` with `c 0 = 0`, `c (k+1) = 1`. -/
def mkCut' (k : ℕ) (c : ℕ → ℝ) (hc : Monotone c) (h0 : c 0 = 0) (h1 : c (k + 1) = 1) :
    CutVec k :=
  ⟨fun m => c (m + 1), fun m m' h => hc (by simp only [Fin.le_def] at h; omega),
    fun m => ⟨by rw [← h0]; exact hc (Nat.zero_le _), by rw [← h1]; exact hc (by omega)⟩⟩

lemma cutPt_mkCut' (k : ℕ) (c : ℕ → ℝ) (hc : Monotone c) (h0 : c 0 = 0) (h1 : c (k + 1) = 1)
    (i : ℕ) (hi : i ≤ k + 1) : cutPt (mkCut' k c hc h0 h1).1 i = c i := by
  unfold cutPt mkCut'
  split_ifs with h h'
  · subst h; exact h0.symm
  · simp only; congr 1; omega
  · have : i = k + 1 := by omega
    subst this; exact h1.symm

lemma integral_mkCut' (k : ℕ) (c : ℕ → ℝ) (hc : Monotone c) (h0 : c 0 = 0) (h1 : c (k + 1) = 1)
    (j : Fin 2) (v : ℝ → ℝ) (hv : IntegrableOn v (Icc (0 : ℝ) 1)) :
    pieceValue v (altPiece (mkCut' k c hc h0 h1).1 j) =
      ∑ i ∈ Finset.range (k + 1), if i % 2 = (j : ℕ) then ∫ t in c i..c (i + 1), v t else 0 := by
  unfold pieceValue
  rw [integral_altPiece _ j v hv, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [cutPt_mkCut' k c hc h0 h1 i (by omega), cutPt_mkCut' k c hc h0 h1 (i + 1) (by omega)]

lemma pv_add_rev' {k : ℕ} (x : CutVec k) (j : Fin 2) (v : ℝ → ℝ)
    (hv : IntegrableOn v (Icc (0 : ℝ) 1)) :
    pieceValue v (altPiece x.1 j) + pieceValue v (altPiece x.1 j.rev) =
      ∫ t in Icc (0 : ℝ) 1, v t := by
  fin_cases j
  · exact pieceValue_add x v hv
  · rw [add_comm]; exact pieceValue_add x v hv

lemma pv_nonneg_of {k : ℕ} (x : CutVec k) (j : Fin 2) (v : ℝ → ℝ)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ v t) : 0 ≤ pieceValue v (altPiece x.1 j) := by
  unfold pieceValue
  apply setIntegral_nonneg (altPiece_measurable x j)
  intro t ht
  exact hv t (altPiece_subset x j ht)

/-- The one-cut vector `(p, 1, …, 1)`. -/
def oneCut (k : ℕ) (hk : 1 ≤ k) (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) : CutVec k :=
  mkCut' k (fun i => if i = 0 then 0 else if i = 1 then p else 1)
    (by
      apply monotone_nat_of_le_succ
      intro i
      rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with h | h | h
      · subst h; simp [hp.1]
      · subst h; simp [hp.2]
      · simp [show i ≠ 0 by omega, show i ≠ 1 by omega])
    (by simp) (by simp; omega)

lemma pv_oneCut (k : ℕ) (hk : 1 ≤ k) (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) (v : ℝ → ℝ)
    (hv : IntegrableOn v (Icc (0 : ℝ) 1)) :
    pieceValue v (altPiece (oneCut k hk p hp).1 0) = ∫ t in (0 : ℝ)..p, v t := by
  unfold oneCut
  rw [integral_mkCut' _ _ _ _ _ 0 v hv, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    by_cases h : i % 2 = ((0 : Fin 2) : ℕ)
    · have h2 : 2 ≤ i := by simp only [Fin.val_zero] at h; omega
      rw [if_pos h]
      rw [if_neg (show i ≠ 0 by omega), if_neg (show i ≠ 1 by omega),
        if_neg (show i + 1 ≠ 0 by omega), if_neg (show i + 1 ≠ 1 by omega),
        intervalIntegral.integral_same]
    · rw [if_neg h]
  · intro h; simp at h

lemma bdd_stack {k : ℕ} (vA vB : ℝ → ℝ) (hvA : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ vA t)
    (hvAi : IntegrableOn vA (Icc (0 : ℝ) 1)) (htot : ∫ t in Icc (0 : ℝ) 1, vA t = 1) :
    BddAbove {u : ℝ | ∃ (a : (kCutGame k).Act) (j : Fin 2),
      pieceValue vB ((kCutGame k).pieces a j) ≤ pieceValue vB ((kCutGame k).pieces a j.rev) ∧
        u = pieceValue vA ((kCutGame k).pieces a j)} := by
  refine ⟨1, ?_⟩
  rintro u ⟨a, j, _, rfl⟩
  have h1 := pv_add_rev' a j vA hvAi
  have h2 := pv_nonneg_of a j.rev vA hvA
  show pieceValue vA (altPiece a.1 j) ≤ 1
  linarith

/-- An element of the Stackelberg set gives a lower bound on the Stackelberg value. -/
lemma le_stackValue {k : ℕ} (vA vB : ℝ → ℝ) (hvA : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ vA t)
    (hvAi : IntegrableOn vA (Icc (0 : ℝ) 1)) (htot : ∫ t in Icc (0 : ℝ) 1, vA t = 1)
    (x : CutVec k) (j : Fin 2)
    (hx : pieceValue vB (altPiece x.1 j) ≤ pieceValue vB (altPiece x.1 j.rev)) :
    pieceValue vA (altPiece x.1 j) ≤ stackValue (kCutGame k) vA vB := by
  unfold stackValue
  exact le_csSup (bdd_stack vA vB hvA hvAi htot) ⟨x, j, hx, rfl⟩

/-- Any piece Bob weakly prefers to give away is bounded by the Stackelberg value. -/
lemma stack_lower_oneCut (k : ℕ) (hk : 1 ≤ k) (vA vB : ℝ → ℝ)
    (hvA : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ vA t)
    (hvAi : IntegrableOn vA (Icc (0 : ℝ) 1)) (htot : ∫ t in Icc (0 : ℝ) 1, vA t = 1)
    (hvBi : IntegrableOn vB (Icc (0 : ℝ) 1)) (htotB : ∫ t in Icc (0 : ℝ) 1, vB t = 1)
    (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) (hB : ∫ t in (0 : ℝ)..p, vB t ≤ 1 / 2) :
    ∫ t in (0 : ℝ)..p, vA t ≤ stackValue (kCutGame k) vA vB := by
  have := le_stackValue (k := k) vA vB hvA hvAi htot (oneCut k hk p hp) 0 (by
    have h := pv_add_rev' (oneCut k hk p hp) 0 vB hvBi
    rw [pv_oneCut k hk p hp vB hvBi] at h ⊢
    linarith)
  rwa [pv_oneCut k hk p hp vA hvAi] at this

/-- A myopic Bob strategy for a density. -/
noncomputable def myopicBob (k : ℕ) (v : ℝ → ℝ) : BobStrategy (kCutGame k) :=
  fun _ _ a => by
    classical
    exact if pieceValue v ((kCutGame k).pieces a 1) ≤ pieceValue v ((kCutGame k).pieces a 0)
      then 0 else 1

lemma myopicBob_isMyopic (k : ℕ) (v : ℝ → ℝ) : IsMyopic (kCutGame k) v (myopicBob k v) := by
  intro T h a
  unfold myopicBob
  split_ifs with hh
  · exact hh
  · exact (lt_of_not_ge hh).le

/-- Primitive of a density. -/
lemma continuousOn_prim (v : ℝ → ℝ) (hv : IntegrableOn v (Icc (0 : ℝ) 1)) :
    ContinuousOn (fun x => ∫ t in (0 : ℝ)..x, v t) (Icc (0 : ℝ) 1) := by
  have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := v) (a := 0) (b := 1)
    (by rwa [uIcc_of_le zero_le_one])
  rwa [uIcc_of_le zero_le_one] at this

lemma exists_prim_eq (v : ℝ → ℝ) (hv : IntegrableOn v (Icc (0 : ℝ) 1))
    (htot : ∫ t in Icc (0 : ℝ) 1, v t = 1) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
    ∃ p ∈ Icc (0 : ℝ) 1, ∫ t in (0 : ℝ)..p, v t = y := by
  have h := intermediate_value_Icc zero_le_one (continuousOn_prim v hv)
  have h1 : ∫ t in (0 : ℝ)..1, v t = 1 := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]; exact htot
  have : y ∈ Icc (∫ t in (0 : ℝ)..0, v t) (∫ t in (0 : ℝ)..1, v t) := by
    rw [intervalIntegral.integral_same, h1]; exact hy
  obtain ⟨p, hp, hp'⟩ := h this
  exact ⟨p, hp, hp'⟩

lemma ii_of_on (v : ℝ → ℝ) (hv : IntegrableOn v (Icc (0 : ℝ) 1)) (a b : ℝ)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) : IntervalIntegrable v volume a b := by
  apply (hv.mono_set _).intervalIntegrable
  exact uIcc_subset_Icc ha hb

lemma prim_mono (v : ℝ → ℝ) (hv : IntegrableOn v (Icc (0 : ℝ) 1))
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ v t) (a b : ℝ) (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) :
    ∫ t in (0 : ℝ)..a, v t ≤ ∫ t in (0 : ℝ)..b, v t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := a)
    (ii_of_on v hv 0 a ⟨le_rfl, zero_le_one⟩ ha) (ii_of_on v hv a b ha hb)]
  have : 0 ≤ ∫ t in a..b, v t := by
    exact intervalIntegral.integral_nonneg hab
      (fun u hu => hpos u ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩)
  linarith

end Aux

end DuelingMultiPieces

namespace DuelingMultiPieces

open MeasureTheory Set

namespace Aux

/-! ### The played history -/

lemma history_length (G : CakeGame) (SA : AliceStrategy G) (SB : BobStrategy G) (T t : ℕ) :
    (history G SA SB T t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [history, ih]

lemma history_getElem? (G : CakeGame) (SA : AliceStrategy G) (SB : BobStrategy G) (T t j : ℕ)
    (hj : j < t) :
    (history G SA SB T t)[j]? = some (aliceAct G SA SB T j, bobBin G SA SB T j) := by
  induction t with
  | zero => omega
  | succ t ih =>
    simp only [history]
    rcases Nat.lt_or_ge j t with h | h
    · rw [List.getElem?_append_left (by rw [history_length]; exact h)]
      exact ih h
    · have : j = t := by omega
      subst this
      rw [List.getElem?_append_right (by rw [history_length]), history_length]
      simp [aliceAct, bobBin]

/-- Bob's bin recorded at index `j` of a history (default `0`). -/
def binAt {G : CakeGame} (h : List (G.Act × Fin 2)) (j : ℕ) : Fin 2 :=
  match h[j]? with
  | some p => p.2
  | none => 0

lemma binAt_history (G : CakeGame) (SA : AliceStrategy G) (SB : BobStrategy G) (T t j : ℕ)
    (hj : j < t) : binAt (history G SA SB T t) j = bobBin G SA SB T j := by
  unfold binAt; rw [history_getElem? G SA SB T t j hj]

/-! ### The two-cut learning algorithm -/

/-- Parameters: grid size `M`, binary-search depth `L`, repetitions `R`, shift `s`. -/
structure P2 where
  M : ℕ
  L : ℕ
  R : ℕ
  s : ℝ

/-- Grid point `z_i = i / M`. -/
noncomputable def zg (p : P2) (i : ℕ) : ℝ := (i : ℝ) / p.M

/-- Majority answer of binary-search step `q`: `true` iff bin `1` was chosen in more than
half of the `R` rounds `qR, …, qR + R - 1`. -/
def maj (p : P2) (ans : ℕ → Fin 2) (q : ℕ) : Bool :=
  decide (p.R < 2 * ((Finset.range p.R).filter (fun r => ans (q * p.R + r) = 1)).card)

/-- Binary-search state `(lo, hi)` of block `i` after `n` steps. -/
noncomputable def bst (p : P2) (ans : ℕ → Fin 2) (i : ℕ) : ℕ → ℝ × ℝ
  | 0 => (zg p i, 1)
  | n + 1 =>
    let lh := bst p ans i n
    if maj p ans (i * p.L + n) then (lh.1, (lh.1 + lh.2) / 2) else ((lh.1 + lh.2) / 2, lh.2)

/-- Number of exploration rounds. -/
def E2 (p : P2) : ℕ := (p.M + 1) * p.L * p.R

/-- The cut made in exploration round `t`. -/
noncomputable def exploreAct (p : P2) (ans : ℕ → Fin 2) (t : ℕ) : CutVec 2 :=
  let q := t / p.R
  let lh := bst p ans (q / p.L) (q % p.L)
  mk2 (zg p (q / p.L)) ((lh.1 + lh.2) / 2)

/-- Final binary-search state of block `i`. -/
noncomputable def fin2 (p : P2) (ans : ℕ → Fin 2) (i : ℕ) : ℝ × ℝ := bst p ans i p.L

/-- Candidate cut: `false` = Alice takes `[z_i, lo - s]` (bin `1`), `true` = Alice takes the
complement of `[z_i, hi + s]` (bin `0`). -/
noncomputable def candCut (p : P2) (ans : ℕ → Fin 2) (i : ℕ) (b : Bool) : CutVec 2 :=
  if b then mk2 (zg p i) ((fin2 p ans i).2 + p.s)
  else mk2 (zg p i) (max (zg p i) ((fin2 p ans i).1 - p.s))

/-- Alice's bin in a candidate. -/
def candBin (b : Bool) : Fin 2 := if b then 0 else 1

/-- Value of a candidate to Alice (`-1` if a `true` candidate is not certified). -/
noncomputable def candVal (p : P2) (vA : ℝ → ℝ) (ans : ℕ → Fin 2) (c : ℕ × Bool) : ℝ := by
  classical
  exact if c.2 = false ∨ (fin2 p ans c.1).2 + p.s ≤ 1 then
    pieceValue vA (altPiece (candCut p ans c.1 c.2).1 (candBin c.2)) else -1

lemma cand_nonempty (p : P2) : ((Finset.range (p.M + 1)) ×ˢ (Finset.univ : Finset Bool)).Nonempty :=
  ⟨(0, false), by simp⟩

/-- The best candidate. -/
noncomputable def best (p : P2) (vA : ℝ → ℝ) (ans : ℕ → Fin 2) : ℕ × Bool :=
  Classical.choose (Finset.exists_max_image _ (candVal p vA ans) (cand_nonempty p))

lemma best_spec (p : P2) (vA : ℝ → ℝ) (ans : ℕ → Fin 2) :
    best p vA ans ∈ (Finset.range (p.M + 1)) ×ˢ (Finset.univ : Finset Bool) ∧
      ∀ c ∈ (Finset.range (p.M + 1)) ×ˢ (Finset.univ : Finset Bool),
        candVal p vA ans c ≤ candVal p vA ans (best p vA ans) :=
  Classical.choose_spec (Finset.exists_max_image _ (candVal p vA ans) (cand_nonempty p))

/-- The exploitation cut. -/
noncomputable def exploitAct (p : P2) (vA : ℝ → ℝ) (ans : ℕ → Fin 2) : CutVec 2 :=
  candCut p ans (best p vA ans).1 (best p vA ans).2

/-- Answers restricted to indices `< n` (default `0` beyond). -/
def restr (n : ℕ) (ans : ℕ → Fin 2) : ℕ → Fin 2 := fun j => if j < n then ans j else 0

/-- **The algorithm.** -/
noncomputable def alg2 (P : ℕ → P2) (vA : ℝ → ℝ) : AliceStrategy (kCutGame 2) := fun T h =>
  if h.length < E2 (P T) then exploreAct (P T) (restr h.length (binAt h)) h.length
  else exploitAct (P T) vA (restr (E2 (P T)) (binAt h))

/-! ### Congruence: the algorithm only reads past answers -/

lemma maj_congr (p : P2) (ans ans' : ℕ → Fin 2) (q : ℕ)
    (h : ∀ j < (q + 1) * p.R, ans j = ans' j) : maj p ans q = maj p ans' q := by
  unfold maj
  have : (Finset.range p.R).filter (fun r => ans (q * p.R + r) = 1) =
      (Finset.range p.R).filter (fun r => ans' (q * p.R + r) = 1) := by
    apply Finset.filter_congr
    intro r hr
    rw [Finset.mem_range] at hr
    rw [h _ (by nlinarith)]
  rw [this]

lemma bst_congr (p : P2) (ans ans' : ℕ → Fin 2) (i n : ℕ)
    (h : ∀ j < (i * p.L + n) * p.R, ans j = ans' j) : bst p ans i n = bst p ans' i n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [bst]
    rw [ih (fun j hj => h j (by nlinarith)),
      maj_congr p ans ans' _ (fun j hj => h j (by nlinarith))]

lemma fin2_congr (p : P2) (ans ans' : ℕ → Fin 2) (i : ℕ) (hi : i ≤ p.M)
    (h : ∀ j < E2 p, ans j = ans' j) : fin2 p ans i = fin2 p ans' i := by
  unfold fin2
  apply bst_congr
  intro j hj
  apply h
  unfold E2
  have : (i * p.L + p.L) * p.R ≤ (p.M + 1) * p.L * p.R := by
    apply Nat.mul_le_mul_right
    nlinarith
  omega

lemma candVal_congr (p : P2) (vA : ℝ → ℝ) (ans ans' : ℕ → Fin 2)
    (h : ∀ j < E2 p, ans j = ans' j) (c : ℕ × Bool) (hc : c.1 ≤ p.M) :
    candVal p vA ans c = candVal p vA ans' c := by
  unfold candVal candCut
  rw [fin2_congr p ans ans' c.1 hc h]

lemma restr_history (G : CakeGame) (SA : AliceStrategy G) (SB : BobStrategy G) (T t n : ℕ)
    (hn : n ≤ t) : restr n (binAt (history G SA SB T t)) = restr n (fun j => bobBin G SA SB T j) := by
  funext j
  unfold restr
  split_ifs with h
  · exact binAt_history G SA SB T t j (by omega)
  · rfl

lemma exploreAct_restr (p : P2) (ans : ℕ → Fin 2) (t : ℕ) :
    exploreAct p (restr t ans) t = exploreAct p ans t := by
  unfold exploreAct
  simp only
  rw [bst_congr p (restr t ans) ans]
  intro j hj
  unfold restr
  rw [if_pos]
  have h1 : (t / p.R / p.L * p.L + t / p.R % p.L) = t / p.R := Nat.div_add_mod' _ _
  rw [h1] at hj
  have h2 : t / p.R * p.R ≤ t := Nat.div_mul_le_self t p.R
  omega

/-- Alice's action in the actual play. -/
lemma alg2_act (P : ℕ → P2) (vA : ℝ → ℝ) (SB : BobStrategy (kCutGame 2)) (T t : ℕ) :
    aliceAct (kCutGame 2) (alg2 P vA) SB T t =
      if t < E2 (P T) then exploreAct (P T) (fun j => bobBin (kCutGame 2) (alg2 P vA) SB T j) t
      else exploitAct (P T) vA (restr (E2 (P T)) (fun j => bobBin (kCutGame 2) (alg2 P vA) SB T j)) := by
  have key : ∀ h : List ((kCutGame 2).Act × Fin 2), alg2 P vA T h =
      if h.length < E2 (P T) then exploreAct (P T) (restr h.length (binAt h)) h.length
      else exploitAct (P T) vA (restr (E2 (P T)) (binAt h)) := fun h => rfl
  rw [show aliceAct (kCutGame 2) (alg2 P vA) SB T t =
    alg2 P vA T (history (kCutGame 2) (alg2 P vA) SB T t) from rfl, key, history_length]
  split_ifs with h
  · rw [restr_history _ _ _ T t t le_rfl, exploreAct_restr]
  · rw [restr_history _ _ _ T t _ (by omega)]

end Aux

end DuelingMultiPieces

namespace DuelingMultiPieces

open MeasureTheory Set

namespace Aux

/-! ### Generic facts on 2-cut vectors -/

lemma cut2_props (x : CutVec 2) : 0 ≤ x.1 0 ∧ x.1 0 ≤ x.1 1 ∧ x.1 1 ≤ 1 :=
  ⟨(x.2.2 0).1, x.2.1 (by decide), (x.2.2 1).2⟩

lemma pv_cut2 {δ Δ : ℝ} {v : ℝ → ℝ} (hv : IsDensity δ Δ v) (x : CutVec 2) :
    pieceValue v (altPiece x.1 1) = ival v (x.1 0) (x.1 1) ∧
      pieceValue v (altPiece x.1 0) = 1 - ival v (x.1 0) (x.1 1) := by
  have hs := pieceValue_add x v hv.1
  rw [hv.2.2] at hs
  have hb1 : pieceValue v (altPiece x.1 1) = ival v (x.1 0) (x.1 1) := by
    unfold pieceValue
    rw [integral_altPiece x 1 v hv.1]
    have : (Finset.range (2 + 1)).filter (fun i => i % 2 = ((1 : Fin 2) : ℕ)) = {1} := by decide
    rw [this, Finset.sum_singleton]
    rfl
  exact ⟨hb1, by linarith⟩

lemma mk2_val (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (mk2 a b).1 0 = a ∧ (mk2 a b).1 1 = b := by
  have h := mk2_cutPt a b ha hab hb
  exact ⟨h.2.1, h.2.2.1⟩

lemma pv_nonneg_dens {δ Δ : ℝ} {v : ℝ → ℝ} (hv : IsDensity δ Δ v) (hδ : 0 < δ) {k : ℕ}
    (x : CutVec k) (j : Fin 2) : 0 ≤ pieceValue v (altPiece x.1 j) := by
  unfold pieceValue
  apply setIntegral_nonneg (altPiece_measurable x j)
  intro t ht
  exact hδ.le.trans (hv.2.1 t (altPiece_subset x j ht)).1

lemma pv_le_one_dens {δ Δ : ℝ} {v : ℝ → ℝ} (hv : IsDensity δ Δ v) (hδ : 0 < δ) {k : ℕ}
    (x : CutVec k) (j : Fin 2) : pieceValue v (altPiece x.1 j) ≤ 1 := by
  have h := pieceValue_add x v hv.1
  rw [hv.2.2] at h
  have h0 := pv_nonneg_dens hv hδ x 0
  have h1 := pv_nonneg_dens hv hδ x 1
  fin_cases j <;> simp <;> linarith

lemma stack_set_nonempty (k : ℕ) (vA vB : ℝ → ℝ) :
    {u : ℝ | ∃ (a : (kCutGame k).Act) (j : Fin 2),
      pieceValue vB ((kCutGame k).pieces a j) ≤ pieceValue vB ((kCutGame k).pieces a j.rev) ∧
        u = pieceValue vA ((kCutGame k).pieces a j)}.Nonempty := by
  let a : (kCutGame k).Act := ⟨fun _ => 0, fun _ _ _ => le_rfl, fun _ => ⟨le_rfl, zero_le_one⟩⟩
  by_cases h : pieceValue vB ((kCutGame k).pieces a 0) ≤ pieceValue vB ((kCutGame k).pieces a 1)
  · exact ⟨_, a, 0, h, rfl⟩
  · exact ⟨_, a, 1, (lt_of_not_ge h).le, rfl⟩

lemma stack_le_one {δ Δ : ℝ} {vA : ℝ → ℝ} (vB : ℝ → ℝ) (hvA : IsDensity δ Δ vA) (hδ : 0 < δ)
    (k : ℕ) : stackValue (kCutGame k) vA vB ≤ 1 := by
  unfold stackValue
  apply csSup_le (stack_set_nonempty k vA vB)
  rintro u ⟨a, j, _, rfl⟩
  exact pv_le_one_dens hvA hδ a j

lemma stack_le_of {k : ℕ} (vA vB : ℝ → ℝ) (U : ℝ)
    (h : ∀ (x : CutVec k) (j : Fin 2), pieceValue vB (altPiece x.1 j) ≤
      pieceValue vB (altPiece x.1 j.rev) → pieceValue vA (altPiece x.1 j) ≤ U) :
    stackValue (kCutGame k) vA vB ≤ U := by
  unfold stackValue
  apply csSup_le (stack_set_nonempty k vA vB)
  rintro u ⟨a, j, hj, rfl⟩
  exact h a j hj

end Aux

end DuelingMultiPieces

namespace DuelingMultiPieces

open MeasureTheory Set

namespace Aux

/-- Bob's regret in round `t`. -/
noncomputable def termB {G : CakeGame} (vB : ℝ → ℝ) (SA : AliceStrategy G) (SB : BobStrategy G)
    (T t : ℕ) : ℝ :=
  max (pieceValue vB (G.pieces (aliceAct G SA SB T t) 0))
    (pieceValue vB (G.pieces (aliceAct G SA SB T t) 1)) - bobUtil G vB SA SB T t

lemma termB_nonneg {G : CakeGame} (vB : ℝ → ℝ) (SA : AliceStrategy G) (SB : BobStrategy G)
    (T t : ℕ) : 0 ≤ termB vB SA SB T t := by
  unfold termB bobUtil
  generalize bobBin G SA SB T t = b
  fin_cases b
  · simp
  · simp

lemma regB_eq {G : CakeGame} (vB : ℝ → ℝ) (SA : AliceStrategy G) (SB : BobStrategy G) (T : ℕ) :
    regB G vB SA SB T = ∑ t ∈ Finset.range T, termB vB SA SB T t := rfl

lemma regB_nonneg {G : CakeGame} (vB : ℝ → ℝ) (SA : AliceStrategy G) (SB : BobStrategy G)
    (T : ℕ) : 0 ≤ regB G vB SA SB T :=
  Finset.sum_nonneg (fun t _ => termB_nonneg vB SA SB T t)

lemma sum_termB_le {G : CakeGame} (vB : ℝ → ℝ) (SA : AliceStrategy G) (SB : BobStrategy G)
    (T : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.range T) :
    ∑ t ∈ S, termB vB SA SB T t ≤ regB G vB SA SB T := by
  rw [regB_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg hS (fun t _ _ => termB_nonneg vB SA SB T t)

/-- Information from one binary-search step (`R` repeated rounds with the same cut). -/
lemma step_info {δ Δ : ℝ} {vB : ℝ → ℝ} (hvB : IsDensity δ Δ vB) (P : ℕ → P2) (vA : ℝ → ℝ)
    (SB : BobStrategy (kCutGame 2)) (T q : ℕ) (hR : 1 ≤ (P T).R)
    (hq : (q + 1) * (P T).R ≤ T) (a : CutVec 2)
    (ha : ∀ r < (P T).R, aliceAct (kCutGame 2) (alg2 P vA) SB T (q * (P T).R + r) = a) :
    (maj (P T) (fun j => bobBin (kCutGame 2) (alg2 P vA) SB T j) q = true →
      1 / 2 - regB (kCutGame 2) vB (alg2 P vA) SB T / (P T).R ≤ ival vB (a.1 0) (a.1 1)) ∧
    (maj (P T) (fun j => bobBin (kCutGame 2) (alg2 P vA) SB T j) q = false →
      ival vB (a.1 0) (a.1 1) ≤ 1 / 2 + regB (kCutGame 2) vB (alg2 P vA) SB T / (P T).R) := by
  set R := (P T).R with hRdef
  set B := regB (kCutGame 2) vB (alg2 P vA) SB T with hB
  set V := ival vB (a.1 0) (a.1 1) with hV
  have hB0 : 0 ≤ B := regB_nonneg _ _ _ _
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  obtain ⟨hV1, hV0⟩ := pv_cut2 hvB a
  -- sum of Bob's regret over a subset of the step's rounds
  have hsub : ∀ S : Finset ℕ, S ⊆ Finset.range R →
      ∑ r ∈ S, termB vB (alg2 P vA) SB T (q * R + r) ≤ B := by
    intro S hS
    rw [← Finset.sum_image (f := fun t => termB vB (alg2 P vA) SB T t)
      (fun x _ y _ h => by simpa using h)]
    apply sum_termB_le
    intro t ht
    simp only [Finset.mem_image] at ht
    obtain ⟨r, hr, rfl⟩ := ht
    have := Finset.mem_range.1 (hS hr)
    rw [Finset.mem_range]; nlinarith
  -- the round-regret of choosing bin `b`
  have hterm : ∀ r < R, ∀ b : Fin 2,
      bobBin (kCutGame 2) (alg2 P vA) SB T (q * R + r) = b →
        (if b = 0 then 2 * V - 1 else 1 - 2 * V) ≤ termB vB (alg2 P vA) SB T (q * R + r) := by
    intro r hr b hb
    unfold termB bobUtil
    rw [hb, ha r hr]
    change _ ≤ max (pieceValue vB (altPiece a.1 0)) (pieceValue vB (altPiece a.1 1)) -
      pieceValue vB (altPiece a.1 b)
    rw [hV1, hV0]
    fin_cases b
    · simp only [Fin.zero_eta, Fin.isValue, if_true]
      have := le_max_right (1 - V) V; linarith
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, if_false]
      have := le_max_left (1 - V) V; linarith
  set S1 := (Finset.range R).filter (fun r => bobBin (kCutGame 2) (alg2 P vA) SB T (q * R + r) = 1)
  set S0 := (Finset.range R).filter (fun r => ¬ bobBin (kCutGame 2) (alg2 P vA) SB T (q * R + r) = 1)
  have hcard : S1.card + S0.card = R := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
  have hmaj : maj (P T) (fun j => bobBin (kCutGame 2) (alg2 P vA) SB T j) q =
      decide (R < 2 * S1.card) := rfl
  constructor
  · intro h
    rw [hmaj, decide_eq_true_iff] at h
    have hsum : (S1.card : ℝ) * (1 - 2 * V) ≤ B := by
      calc (S1.card : ℝ) * (1 - 2 * V) = ∑ r ∈ S1, (1 - 2 * V) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ r ∈ S1, termB vB (alg2 P vA) SB T (q * R + r) := by
          apply Finset.sum_le_sum
          intro r hr
          simp only [S1, Finset.mem_filter, Finset.mem_range] at hr
          have := hterm r hr.1 1 hr.2
          simpa using this
        _ ≤ B := hsub S1 (Finset.filter_subset _ _)
    have hc : (R : ℝ) < 2 * S1.card := by exact_mod_cast h
    by_contra hcon
    push Not at hcon
    have h3 : B / R * R = B := div_mul_cancel₀ B hRpos.ne'
    set τ := B / R
    have h1 : 0 < 1 - 2 * V - 2 * τ := by linarith
    have hτ0 : 0 ≤ τ := div_nonneg hB0 hRpos.le
    have h5 := mul_pos (show (0 : ℝ) < S1.card by linarith) h1
    have h6 := mul_nonneg (show (0 : ℝ) ≤ 2 * S1.card - R by linarith) hτ0
    nlinarith
  · intro h
    rw [hmaj, decide_eq_false_iff_not, not_lt] at h
    have hsum : (S0.card : ℝ) * (2 * V - 1) ≤ B := by
      calc (S0.card : ℝ) * (2 * V - 1) = ∑ r ∈ S0, (2 * V - 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ r ∈ S0, termB vB (alg2 P vA) SB T (q * R + r) := by
          apply Finset.sum_le_sum
          intro r hr
          simp only [S0, Finset.mem_filter, Finset.mem_range] at hr
          have hb0 : bobBin (kCutGame 2) (alg2 P vA) SB T (q * R + r) = 0 := by
            have := hr.2
            generalize bobBin (kCutGame 2) (alg2 P vA) SB T (q * R + r) = b at this ⊢
            fin_cases b
            · rfl
            · exact absurd rfl this
          have := hterm r hr.1 0 hb0
          simpa using this
        _ ≤ B := hsub S0 (Finset.filter_subset _ _)
    have hc : (R : ℝ) ≤ 2 * S0.card := by
      have : R ≤ 2 * S0.card := by omega
      exact_mod_cast this
    by_contra hcon
    push Not at hcon
    have h3 : B / R * R = B := div_mul_cancel₀ B hRpos.ne'
    set τ := B / R
    have h1 : 0 < 2 * V - 1 - 2 * τ := by linarith
    have hτ0 : 0 ≤ τ := div_nonneg hB0 hRpos.le
    have h5 := mul_pos (show (0 : ℝ) < S0.card by linarith) h1
    have h6 := mul_nonneg (show (0 : ℝ) ≤ 2 * S0.card - R by linarith) hτ0
    nlinarith

end Aux

end DuelingMultiPieces

namespace DuelingMultiPieces

open MeasureTheory Set

namespace Aux

/-! ### Index cuts on a grid -/

section Grid

/-- Extended index sequence of an index cut `J` (`0, J_1, …, J_k, N+1, N+1, …`). -/
def jPt {k : ℕ} (N : ℕ) (J : Fin k → ℕ) (i : ℕ) : ℕ :=
  if h0 : i = 0 then 0 else if h : i ≤ k then J ⟨i - 1, by omega⟩ else N + 1

/-- Validity: monotone, bounded by `N + 1`. -/
def JOK {k : ℕ} (N : ℕ) (J : Fin k → ℕ) : Prop := Monotone J ∧ ∀ j, J j ≤ N + 1

lemma jPt_zero {k : ℕ} (N : ℕ) (J : Fin k → ℕ) : jPt N J 0 = 0 := by simp [jPt]

lemma jPt_gt {k : ℕ} (N : ℕ) (J : Fin k → ℕ) {i : ℕ} (h : k < i) : jPt N J i = N + 1 := by
  unfold jPt; rw [dif_neg (by omega), dif_neg (by omega)]

lemma jPt_le {k : ℕ} (N : ℕ) (J : Fin k → ℕ) (hJ : JOK N J) (i : ℕ) : jPt N J i ≤ N + 1 := by
  unfold jPt
  split_ifs
  · omega
  · exact hJ.2 _
  · exact le_rfl

lemma jPt_succ_le {k : ℕ} (N : ℕ) (J : Fin k → ℕ) (hJ : JOK N J) (i : ℕ) :
    jPt N J i ≤ jPt N J (i + 1) := by
  by_cases h0 : i = 0
  · subst h0; rw [jPt_zero]; exact Nat.zero_le _
  by_cases h1 : i + 1 ≤ k
  · have e1 : jPt N J i = J ⟨i - 1, by omega⟩ := by
      unfold jPt; rw [dif_neg h0, dif_pos (by omega)]
    have e2 : jPt N J (i + 1) = J ⟨i + 1 - 1, by omega⟩ := by
      unfold jPt; rw [dif_neg (by omega), dif_pos h1]
    rw [e1, e2]; exact hJ.1 (Fin.mk_le_mk.2 (by omega))
  · rw [jPt_gt N J (show k < i + 1 by omega)]; exact jPt_le N J hJ i

lemma jPt_mono {k : ℕ} (N : ℕ) (J : Fin k → ℕ) (hJ : JOK N J) : Monotone (jPt N J) :=
  monotone_nat_of_le_succ (jPt_succ_le N J hJ)


/-- Cell indices of bin `a`. -/
def cellsOf {k : ℕ} (N : ℕ) (J : Fin k → ℕ) (a : ℕ) : Finset ℕ :=
  ((Finset.range (k + 1)).filter (fun i => i % 2 = a)).biUnion
    (fun i => Finset.Ico (jPt N J i) (jPt N J (i + 1)))

lemma ico_disj {k : ℕ} (N : ℕ) (J : Fin k → ℕ) (hJ : JOK N J) {i i' : ℕ} (h : i ≠ i') :
    Disjoint (Finset.Ico (jPt N J i) (jPt N J (i + 1)))
      (Finset.Ico (jPt N J i') (jPt N J (i' + 1))) := by
  rw [Finset.disjoint_left]
  intro j h1 h2
  rw [Finset.mem_Ico] at h1 h2
  rcases lt_or_gt_of_ne h with h | h
  · have := jPt_mono N J hJ (show i + 1 ≤ i' by omega); omega
  · have := jPt_mono N J hJ (show i' + 1 ≤ i by omega); omega

/-- Sum over the cells of a bin = sum of telescoped differences. -/
lemma sum_cellsOf {k : ℕ} (N : ℕ) (J : Fin k → ℕ) (hJ : JOK N J) (a : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ cellsOf N J a, (f (j + 1) - f j) =
      ∑ i ∈ (Finset.range (k + 1)).filter (fun i => i % 2 = a),
        (f (jPt N J (i + 1)) - f (jPt N J i)) := by
  unfold cellsOf
  rw [Finset.sum_biUnion (fun i _ i' _ h => ico_disj N J hJ h)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_Ico_sub f (jPt_succ_le N J hJ i)

lemma cellsOf_sub {k : ℕ} (N : ℕ) (J : Fin k → ℕ) (hJ : JOK N J) (a : ℕ) :
    cellsOf N J a ⊆ Finset.range (N + 1) := by
  intro j hj
  unfold cellsOf at hj
  rw [Finset.mem_biUnion] at hj
  obtain ⟨i, _, hi⟩ := hj
  rw [Finset.mem_Ico] at hi
  have := jPt_le N J hJ (i + 1)
  rw [Finset.mem_range]; omega

lemma cellsOf_disj {k : ℕ} (N : ℕ) (J : Fin k → ℕ) (hJ : JOK N J) :
    Disjoint (cellsOf N J 0) (cellsOf N J 1) := by
  unfold cellsOf
  rw [Finset.disjoint_biUnion_left]
  intro i hi
  rw [Finset.disjoint_biUnion_right]
  intro i' hi'
  simp only [Finset.mem_filter] at hi hi'
  exact ico_disj N J hJ (by omega)

lemma card_cellsOf {k : ℕ} (N : ℕ) (J : Fin k → ℕ) (hJ : JOK N J) (a : ℕ) :
    (cellsOf N J a).card = ∑ i ∈ (Finset.range (k + 1)).filter (fun i => i % 2 = a),
      (jPt N J (i + 1) - jPt N J i) := by
  unfold cellsOf
  rw [Finset.card_biUnion (fun i _ i' _ h => ico_disj N J hJ h)]
  apply Finset.sum_congr rfl
  intro i _
  exact Nat.card_Ico _ _

lemma card_cellsOf_add {k : ℕ} (N : ℕ) (J : Fin k → ℕ) (hJ : JOK N J) :
    (cellsOf N J 0).card + (cellsOf N J 1).card = N + 1 := by
  rw [card_cellsOf N J hJ 0, card_cellsOf N J hJ 1]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (k + 1))
    (fun i => i % 2 = 0) (fun i => jPt N J (i + 1) - jPt N J i)
  have hfilt : (Finset.range (k + 1)).filter (fun i => ¬ i % 2 = 0) =
      (Finset.range (k + 1)).filter (fun i => i % 2 = 1) := by
    apply Finset.filter_congr; intro i _; omega
  rw [hfilt] at hsplit
  rw [hsplit, Finset.sum_range_tsub (jPt_mono N J hJ), jPt_zero, jPt_gt N J (by omega)]
  simp

lemma cellsOf_union {k : ℕ} (N : ℕ) (J : Fin k → ℕ) (hJ : JOK N J) :
    cellsOf N J 0 ∪ cellsOf N J 1 = Finset.range (N + 1) := by
  apply Finset.eq_of_subset_of_card_le
    (Finset.union_subset (cellsOf_sub N J hJ 0) (cellsOf_sub N J hJ 1))
  rw [Finset.card_union_of_disjoint (cellsOf_disj N J hJ), card_cellsOf_add N J hJ,
    Finset.card_range]

lemma jPt_update {k : ℕ} (N : ℕ) (J : Fin k → ℕ) (p : Fin k) (v : ℕ) (i : ℕ) :
    jPt N (Function.update J p v) i = if i = p.val + 1 then v else jPt N J i := by
  unfold jPt
  by_cases h0 : i = 0
  · rw [dif_pos h0, dif_pos h0, if_neg (by omega)]
  rw [dif_neg h0, dif_neg h0]
  by_cases h1 : i ≤ k
  · rw [dif_pos h1, dif_pos h1, Function.update_apply]
    by_cases h2 : i = p.val + 1
    · rw [if_pos (Fin.ext (by simp; omega)), if_pos h2]
    · rw [if_neg (fun h => h2 (by rw [Fin.ext_iff] at h; simp at h; omega)), if_neg h2]
  · rw [dif_neg h1, dif_neg h1, if_neg (by have := p.isLt; omega)]

lemma mem_cellsOf {k : ℕ} (N : ℕ) (J : Fin k → ℕ) (a x : ℕ) :
    x ∈ cellsOf N J a ↔ ∃ i, i < k + 1 ∧ i % 2 = a ∧ jPt N J i ≤ x ∧ x < jPt N J (i + 1) := by
  unfold cellsOf
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨i, ⟨h1, h2⟩, h3, h4⟩; exact ⟨i, h1, h2, h3, h4⟩
  · rintro ⟨i, h1, h2, h3, h4⟩; exact ⟨i, ⟨h1, h2⟩, h3, h4⟩

/-- Validity of an updated index cut. -/
lemma JOK_update {k : ℕ} (N : ℕ) (J : Fin k → ℕ) (hJ : JOK N J) (p : Fin k) (v : ℕ)
    (hlo : jPt N J p.val ≤ v) (hhi : v ≤ jPt N J (p.val + 2)) : JOK N (Function.update J p v) := by
  have hmono := jPt_mono N J hJ
  have hext : ∀ j : Fin k, J j = jPt N J (j.val + 1) := fun j => by
    unfold jPt; rw [dif_neg (by omega), dif_pos (by omega)]; rfl
  constructor
  · intro j j' hjj'
    have hle : j.val ≤ j'.val := hjj'
    rw [Function.update_apply, Function.update_apply]
    by_cases h1 : j = p
    · by_cases h2 : j' = p
      · rw [if_pos h1, if_pos h2]
      · rw [if_pos h1, if_neg h2, hext j']
        have : p.val < j'.val := by
          rw [h1] at hle
          rcases lt_or_eq_of_le hle with h | h
          · exact h
          · exact absurd (Fin.ext h.symm) h2
        exact hhi.trans (hmono (by omega))
    · by_cases h2 : j' = p
      · rw [if_neg h1, if_pos h2, hext j]
        have : j.val < p.val := by
          rw [h2] at hle
          rcases lt_or_eq_of_le hle with h | h
          · exact h
          · exact absurd (Fin.ext h) h1
        exact (hmono (by omega)).trans hlo
      · rw [if_neg h1, if_neg h2]; exact hJ.1 hjj'
  · intro j
    rw [Function.update_apply]
    split_ifs
    · exact hhi.trans (jPt_le N J hJ _)
    · exact hJ.2 j

lemma move_left {k : ℕ} (N : ℕ) (J : Fin k → ℕ) (hJ : JOK N J) (a i : ℕ) (hik : i < k + 1)
    (hia : i % 2 = a) (hi0 : i ≠ 0) (hlt : jPt N J i < jPt N J (i + 1)) :
    ∃ J' : Fin k → ℕ, JOK N J' ∧ ∃ m ∈ cellsOf N J a, cellsOf N J' a = (cellsOf N J a).erase m := by
  have hmono := jPt_mono N J hJ
  let p : Fin k := ⟨i - 1, by omega⟩
  have hq : p.val + 1 = i := by simp [p]; omega
  have hE : ∀ i', jPt N (Function.update J p (jPt N J i + 1)) i' =
      if i' = i then jPt N J i + 1 else jPt N J i' := fun i' => by
    rw [jPt_update, hq]
  refine ⟨Function.update J p (jPt N J i + 1), JOK_update N J hJ p _ ?_ ?_, jPt N J i, ?_, ?_⟩
  · have : p.val ≤ i := by omega
    have := hmono this; omega
  · rw [show p.val + 2 = i + 1 by omega]; omega
  · rw [mem_cellsOf]; exact ⟨i, hik, hia, le_rfl, hlt⟩
  ext y
  rw [Finset.mem_erase, mem_cellsOf, mem_cellsOf]
  constructor
  · rintro ⟨i', hi', hia', h1, h2⟩
    rw [hE] at h1 h2
    have e2 : i' + 1 ≠ i := by omega
    rw [if_neg e2] at h2
    by_cases e3 : i' = i
    · rw [if_pos e3] at h1; subst e3
      exact ⟨by omega, i', hi', hia', by omega, h2⟩
    · rw [if_neg e3] at h1
      refine ⟨?_, i', hi', hia', h1, h2⟩
      intro hy
      rcases lt_or_gt_of_ne e3 with h | h
      · have := hmono (show i' + 1 ≤ i by omega); omega
      · have := hmono (show i + 1 ≤ i' by omega); omega
  · rintro ⟨hy, i', hi', hia', h1, h2⟩
    refine ⟨i', hi', hia', ?_, ?_⟩
    · rw [hE]
      by_cases e3 : i' = i
      · rw [if_pos e3]; subst e3; omega
      · rw [if_neg e3]; exact h1
    · rw [hE, if_neg (by omega)]; exact h2

lemma move_first {k : ℕ} (hk : 1 ≤ k) (N : ℕ) (J : Fin k → ℕ) (hJ : JOK N J)
    (hlt : 0 < jPt N J 1) :
    ∃ J' : Fin k → ℕ, JOK N J' ∧ ∃ m ∈ cellsOf N J 0, cellsOf N J' 0 = (cellsOf N J 0).erase m := by
  have hmono := jPt_mono N J hJ
  let p : Fin k := ⟨0, by omega⟩
  have hq : p.val + 1 = 1 := rfl
  have hE : ∀ i', jPt N (Function.update J p (jPt N J 1 - 1)) i' =
      if i' = 1 then jPt N J 1 - 1 else jPt N J i' := fun i' => by
    rw [jPt_update, hq]
  refine ⟨Function.update J p (jPt N J 1 - 1), JOK_update N J hJ p _ ?_ ?_, jPt N J 1 - 1, ?_, ?_⟩
  · simp [p, jPt_zero]
  · have := hmono (show 1 ≤ p.val + 2 by omega); omega
  · rw [mem_cellsOf]; exact ⟨0, by omega, rfl, by rw [jPt_zero]; omega, by simp; omega⟩
  ext y
  rw [Finset.mem_erase, mem_cellsOf, mem_cellsOf]
  constructor
  · rintro ⟨i', hi', hia', h1, h2⟩
    rw [hE] at h1 h2
    have e3 : i' ≠ 1 := by omega
    rw [if_neg e3] at h1
    by_cases e2 : i' + 1 = 1
    · rw [if_pos e2] at h2
      have : i' = 0 := by omega
      subst this
      exact ⟨by omega, 0, hi', hia', h1, by simp; omega⟩
    · rw [if_neg e2] at h2
      refine ⟨?_, i', hi', hia', h1, h2⟩
      intro hy
      have := hmono (show 1 ≤ i' by omega); omega
  · rintro ⟨hy, i', hi', hia', h1, h2⟩
    refine ⟨i', hi', hia', ?_, ?_⟩
    · rw [hE, if_neg (by omega)]; exact h1
    · rw [hE]
      by_cases e2 : i' + 1 = 1
      · rw [if_pos e2]
        have : i' = 0 := by omega
        subst this
        simp at h2; omega
      · rw [if_neg e2]; exact h2

/-- **One move.** A nonempty bin can lose exactly one cell. -/
lemma move_one {k : ℕ} (hk : 1 ≤ k) (N : ℕ) (J : Fin k → ℕ) (hJ : JOK N J) (a : ℕ)
    (hne : (cellsOf N J a).Nonempty) :
    ∃ J' : Fin k → ℕ, JOK N J' ∧ ∃ m ∈ cellsOf N J a, cellsOf N J' a = (cellsOf N J a).erase m := by
  obtain ⟨x, hx⟩ := hne
  rw [mem_cellsOf] at hx
  obtain ⟨i, hik, hia, hx1, hx2⟩ := hx
  by_cases hi0 : i = 0
  · subst hi0
    have ha : a = 0 := by omega
    subst ha
    exact move_first hk N J hJ (by rw [jPt_zero] at hx1; simp at hx2; omega)
  · exact move_left N J hJ a i hik hia hi0 (by omega)

/-- Iterated moves. -/
lemma move_iter {k : ℕ} (hk : 1 ≤ k) (N : ℕ) (a : ℕ) : ∀ d : ℕ, ∀ J : Fin k → ℕ, JOK N J →
    d ≤ (cellsOf N J a).card →
    ∃ J' : Fin k → ℕ, JOK N J' ∧ cellsOf N J' a ⊆ cellsOf N J a ∧
      (cellsOf N J' a).card + d = (cellsOf N J a).card := by
  intro d
  induction d with
  | zero => intro J hJ _; exact ⟨J, hJ, subset_rfl, by simp⟩
  | succ d ih =>
    intro J hJ hd
    have hne : (cellsOf N J a).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨J1, hJ1, m, hm, heq⟩ := move_one hk N J hJ a hne
    have hc1 : (cellsOf N J1 a).card + 1 = (cellsOf N J a).card := by
      rw [heq, Finset.card_erase_of_mem hm]; have := Finset.card_pos.2 hne; omega
    obtain ⟨J2, hJ2, hsub, hcard⟩ := ih J1 hJ1 (by omega)
    refine ⟨J2, hJ2, fun x hx => ?_, by omega⟩
    have := hsub hx
    rw [heq] at this
    exact Finset.mem_of_mem_erase this

end Grid

/-! ### Cuts on a real grid -/

section GridVal

/-- A grid `0 = g_0 ≤ g_1 ≤ … ≤ g_{N+1} = 1` (constant `1` afterwards). -/
def GridOK (N : ℕ) (g : ℕ → ℝ) : Prop := Monotone g ∧ g 0 = 0 ∧ g (N + 1) = 1 ∧ ∀ i, g i ≤ 1

lemma gridOK_mem {N : ℕ} {g : ℕ → ℝ} (hg : GridOK N g) (i : ℕ) : g i ∈ Icc (0 : ℝ) 1 := by
  refine ⟨?_, hg.2.2.2 i⟩
  have := hg.1 (Nat.zero_le i); rw [hg.2.1] at this; exact this

/-- The cut vector with cut points `g (J m)`. -/
noncomputable def gcut (k : ℕ) (g : ℕ → ℝ) (J : Fin k → ℕ) : CutVec k := by
  classical
  exact ⟨fun m => if Monotone (fun m => g (J m)) ∧ ∀ m, g (J m) ∈ Icc (0 : ℝ) 1 then g (J m) else 0,
    by
      by_cases h : Monotone (fun m => g (J m)) ∧ ∀ m, g (J m) ∈ Icc (0 : ℝ) 1
      · simp only [if_pos h]; exact h
      · simp only [if_neg h]; exact ⟨fun _ _ _ => le_rfl, fun _ => ⟨le_rfl, zero_le_one⟩⟩⟩

lemma gcut_val {k N : ℕ} {g : ℕ → ℝ} (hg : GridOK N g) (J : Fin k → ℕ) (hJ : JOK N J) :
    (gcut k g J).1 = fun m => g (J m) := by
  have h : Monotone (fun m => g (J m)) ∧ ∀ m, g (J m) ∈ Icc (0 : ℝ) 1 :=
    ⟨fun _ _ h => hg.1 (hJ.1 h), fun _ => gridOK_mem hg _⟩
  unfold gcut
  funext m
  simp only [if_pos h]

lemma cutPt_gcut {k N : ℕ} {g : ℕ → ℝ} (hg : GridOK N g) (J : Fin k → ℕ) (hJ : JOK N J)
    (i : ℕ) : cutPt (gcut k g J).1 i = g (jPt N J i) := by
  rw [gcut_val hg J hJ]
  unfold cutPt jPt
  by_cases h0 : i = 0
  · rw [dif_pos h0, dif_pos h0, hg.2.1]
  · rw [dif_neg h0, dif_neg h0]
    by_cases h1 : i ≤ k
    · rw [dif_pos h1, dif_pos h1]
    · rw [dif_neg h1, dif_neg h1, hg.2.2.1]

variable {δ Δ : ℝ}

lemma pv_eq_sum {k : ℕ} {v : ℝ → ℝ} (hv : IsDensity δ Δ v) (x : CutVec k) (a : Fin 2) :
    pieceValue v (altPiece x.1 a) = ∑ i ∈ (Finset.range (k + 1)).filter (fun i => i % 2 = (a : ℕ)),
      (ival v 0 (cutPt x.1 (i + 1)) - ival v 0 (cutPt x.1 i)) := by
  unfold pieceValue
  rw [integral_altPiece x a v hv.1]
  apply Finset.sum_congr rfl
  intro i _
  have := ival_add hv (a := 0) (b := cutPt x.1 i) (c := cutPt x.1 (i + 1)) ⟨le_rfl, zero_le_one⟩
    (cutPt_mem x i) (cutPt_mem x (i + 1))
  have e : (∫ t in cutPt x.1 i..cutPt x.1 (i + 1), v t) = ival v (cutPt x.1 i) (cutPt x.1 (i + 1)) := rfl
  rw [e]; linarith

lemma pv_gcut {k N : ℕ} {g : ℕ → ℝ} {v : ℝ → ℝ} (hv : IsDensity δ Δ v) (hg : GridOK N g)
    (J : Fin k → ℕ) (hJ : JOK N J) (a : Fin 2) :
    pieceValue v (altPiece (gcut k g J).1 a) = ∑ j ∈ cellsOf N J a, ival v (g j) (g (j + 1)) := by
  rw [pv_eq_sum hv]
  simp only [cutPt_gcut hg J hJ]
  rw [← sum_cellsOf N J hJ a (fun j => ival v 0 (g j))]
  apply Finset.sum_congr rfl
  intro j _
  have := ival_add hv (a := 0) (b := g j) (c := g (j + 1)) ⟨le_rfl, zero_le_one⟩
    (gridOK_mem hg j) (gridOK_mem hg (j + 1))
  linarith

lemma cell_nonneg {N : ℕ} {g : ℕ → ℝ} {v : ℝ → ℝ} (hv : IsDensity δ Δ v) (hδ : 0 < δ)
    (hg : GridOK N g) (j : ℕ) : 0 ≤ ival v (g j) (g (j + 1)) :=
  ival_nonneg hv hδ (gridOK_mem hg j) (gridOK_mem hg (j + 1)) (hg.1 (Nat.le_succ j))

/-- Round a point down to the grid. -/
noncomputable def rdown (N : ℕ) (g : ℕ → ℝ) (x : ℝ) : ℕ := by
  classical exact Nat.findGreatest (fun i => g i ≤ x) (N + 1)

lemma rdown_le (N : ℕ) (g : ℕ → ℝ) (x : ℝ) : rdown N g x ≤ N + 1 := by
  unfold rdown; exact Nat.findGreatest_le _

lemma rdown_spec {N : ℕ} {g : ℕ → ℝ} (hg : GridOK N g) {x : ℝ} (hx : 0 ≤ x) :
    g (rdown N g x) ≤ x := by
  classical
  unfold rdown
  exact Nat.findGreatest_spec (P := fun i => g i ≤ x) (m := 0) (Nat.zero_le _)
    (by rw [hg.2.1]; exact hx)

lemma rdown_lt {N : ℕ} {g : ℕ → ℝ} {x : ℝ} (h : rdown N g x ≤ N) : x < g (rdown N g x + 1) := by
  classical
  have := Nat.findGreatest_is_greatest (P := fun i => g i ≤ x) (n := N + 1)
    (k := rdown N g x + 1) (by unfold rdown; omega) (by omega)
  simp only [not_le] at this
  exact this

lemma rdown_mono (N : ℕ) (g : ℕ → ℝ) {x x' : ℝ} (h : x ≤ x') : rdown N g x ≤ rdown N g x' := by
  classical
  unfold rdown
  exact Nat.findGreatest_mono_left (fun i hi => le_trans hi h) _

lemma rdown_one {N : ℕ} {g : ℕ → ℝ} (hg : GridOK N g) : rdown N g 1 = N + 1 := by
  classical
  unfold rdown
  rw [Nat.findGreatest_eq]
  rw [hg.2.2.1]

/-- Rounding error of one point. -/
lemma rdown_err {N : ℕ} {g : ℕ → ℝ} {v : ℝ → ℝ} (hv : IsDensity δ Δ v) (hδ : 0 < δ)
    (hg : GridOK N g) (c : ℝ) (hc : ∀ j ≤ N, ival v (g j) (g (j + 1)) ≤ c) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ ival v (g (rdown N g x)) x ∧ ival v (g (rdown N g x)) x ≤ c := by
  have hr := rdown_spec hg hx.1
  have hm := gridOK_mem hg (rdown N g x)
  refine ⟨ival_nonneg hv hδ hm hx hr, ?_⟩
  by_cases hN : rdown N g x ≤ N
  · have hlt := rdown_lt hN
    have hm1 := gridOK_mem hg (rdown N g x + 1)
    have := ival_mono_right hv hm hx hm1 hlt.le
    have := hc _ hN
    nlinarith [hlt]
  · have e : rdown N g x = N + 1 := by have := rdown_le N g x; omega
    have hc0 : 0 ≤ c := (cell_nonneg hv hδ hg 0).trans (hc 0 (Nat.zero_le _))
    rw [e, hg.2.2.1] at hr ⊢
    have : x = 1 := le_antisymm hx.2 hr
    rw [this, ival_self]; exact hc0

/-- The rounded index cut. -/
noncomputable def rcut {k : ℕ} (N : ℕ) (g : ℕ → ℝ) (y : CutVec k) : Fin k → ℕ :=
  fun m => rdown N g (y.1 m)

lemma rcut_ok {k N : ℕ} (g : ℕ → ℝ) (y : CutVec k) : JOK N (rcut N g y) :=
  ⟨fun _ _ h => rdown_mono N g (y.2.1 h), fun _ => rdown_le N g _⟩

lemma jPt_rcut {k N : ℕ} {g : ℕ → ℝ} (hg : GridOK N g) (y : CutVec k) {i : ℕ} (hi : i ≠ 0) :
    jPt N (rcut N g y) i = rdown N g (cutPt y.1 i) := by
  unfold jPt cutPt
  rw [dif_neg hi, dif_neg hi]
  by_cases h1 : i ≤ k
  · rw [dif_pos h1, dif_pos h1]; rfl
  · rw [dif_neg h1, dif_neg h1, rdown_one hg]

/-- Rounding changes a piece value by at most `2 (k+1) c`. -/
lemma round_err {k N : ℕ} {g : ℕ → ℝ} {v : ℝ → ℝ} (hv : IsDensity δ Δ v) (hδ : 0 < δ)
    (hg : GridOK N g) (c : ℝ) (hc : ∀ j ≤ N, ival v (g j) (g (j + 1)) ≤ c) (y : CutVec k)
    (b : Fin 2) :
    |pieceValue v (altPiece y.1 b) - pieceValue v (altPiece (gcut k g (rcut N g y)).1 b)| ≤
      2 * (k + 1) * c := by
  have hc0 : 0 ≤ c := (cell_nonneg hv hδ hg 0).trans (hc 0 (Nat.zero_le _))
  set e : ℕ → ℝ := fun i => ival v 0 (cutPt y.1 i) - ival v 0 (g (jPt N (rcut N g y) i)) with he
  have hel : ∀ i, |e i| ≤ c := by
    intro i
    by_cases hi : i = 0
    · subst hi
      simp only [he, cutPt_zero, jPt_zero, hg.2.1, sub_self, abs_zero]; exact hc0
    · simp only [he]
      rw [jPt_rcut hg y hi]
      have hx := cutPt_mem y i
      have hm := gridOK_mem hg (rdown N g (cutPt y.1 i))
      have h1 := ival_add hv (a := 0) ⟨le_rfl, zero_le_one⟩ hm hx
      obtain ⟨h2, h3⟩ := rdown_err hv hδ hg c hc hx
      rw [abs_le]; constructor <;> linarith
  rw [pv_eq_sum hv, pv_eq_sum hv]
  simp only [cutPt_gcut hg _ (rcut_ok g y)]
  rw [← Finset.sum_sub_distrib]
  have hsum : ∀ i ∈ (Finset.range (k + 1)).filter (fun i => i % 2 = (b : ℕ)),
      |(ival v 0 (cutPt y.1 (i + 1)) - ival v 0 (cutPt y.1 i)) -
        (ival v 0 (g (jPt N (rcut N g y) (i + 1))) - ival v 0 (g (jPt N (rcut N g y) i)))| ≤ 2 * c := by
    intro i _
    have h1 := hel i
    have h2 := hel (i + 1)
    simp only [he] at h1 h2
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  calc _ ≤ ∑ i ∈ (Finset.range (k + 1)).filter (fun i => i % 2 = (b : ℕ)),
        |(ival v 0 (cutPt y.1 (i + 1)) - ival v 0 (cutPt y.1 i)) -
        (ival v 0 (g (jPt N (rcut N g y) (i + 1))) - ival v 0 (g (jPt N (rcut N g y) i)))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ (Finset.range (k + 1)).filter (fun i => i % 2 = (b : ℕ)), 2 * c :=
        Finset.sum_le_sum hsum
    _ ≤ 2 * (k + 1) * c := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have : (((Finset.range (k + 1)).filter (fun i => i % 2 = (b : ℕ))).card : ℝ) ≤ k + 1 := by
          have := Finset.card_filter_le (Finset.range (k + 1)) (fun i => i % 2 = (b : ℕ))
          rw [Finset.card_range] at this
          exact_mod_cast this
        nlinarith

lemma card_add_rev {k N : ℕ} (J : Fin k → ℕ) (hJ : JOK N J) (a : Fin 2) :
    (cellsOf N J a).card + (cellsOf N J a.rev).card = N + 1 := by
  fin_cases a
  · exact card_cellsOf_add N J hJ
  · have := card_cellsOf_add N J hJ; simp only [Fin.rev] at *; simpa [add_comm] using this

/-- Sum over a set of cells, lower bound. -/
lemma sum_lower {N : ℕ} {g : ℕ → ℝ} {v : ℝ → ℝ} (hv : IsDensity δ Δ v) (hδ : 0 < δ)
    (hg : GridOK N g) (θm : ℝ) (hθm : 0 ≤ θm) (X : Finset ℕ) (hX : X.card ≤ 2)
    (hlow : ∀ j ≤ N, j ∉ X → θm ≤ ival v (g j) (g (j + 1))) (S : Finset ℕ)
    (hS : S ⊆ Finset.range (N + 1)) :
    θm * ((S.card : ℝ) - 2) ≤ ∑ j ∈ S, ival v (g j) (g (j + 1)) := by
  have h1 : ∑ j ∈ S \ X, θm ≤ ∑ j ∈ S \ X, ival v (g j) (g (j + 1)) := by
    apply Finset.sum_le_sum
    intro j hj
    rw [Finset.mem_sdiff] at hj
    exact hlow j (by have := Finset.mem_range.1 (hS hj.1); omega) hj.2
  have h2 : ∑ j ∈ S \ X, ival v (g j) (g (j + 1)) ≤ ∑ j ∈ S, ival v (g j) (g (j + 1)) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun j _ _ => cell_nonneg hv hδ hg j)
  have h3 : (S.card : ℝ) - 2 ≤ ((S \ X).card : ℝ) := by
    have := Finset.le_card_sdiff X S
    have : S.card ≤ (S \ X).card + 2 := by omega
    have : (S.card : ℝ) ≤ ((S \ X).card : ℝ) + 2 := by exact_mod_cast this
    linarith
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  nlinarith

lemma sum_upper {N : ℕ} {g : ℕ → ℝ} {v : ℝ → ℝ} (c : ℝ)
    (hc : ∀ j ≤ N, ival v (g j) (g (j + 1)) ≤ c) (S : Finset ℕ) (hS : S ⊆ Finset.range (N + 1)) :
    ∑ j ∈ S, ival v (g j) (g (j + 1)) ≤ S.card * c := by
  calc ∑ j ∈ S, ival v (g j) (g (j + 1)) ≤ ∑ j ∈ S, c := by
        apply Finset.sum_le_sum
        intro j hj
        exact hc j (by have := Finset.mem_range.1 (hS hj); omega)
    _ = S.card * c := by rw [Finset.sum_const, nsmul_eq_mul]

/-- **Margin of a feasible candidate.** -/
theorem grid_margin {k N : ℕ} {g : ℕ → ℝ} {vB : ℝ → ℝ} (hvB : IsDensity δ Δ vB) (hδ : 0 < δ)
    (hg : GridOK N g) (θm θp : ℝ) (hθm : 0 ≤ θm) (hθ : θm ≤ θp)
    (hcB : ∀ j ≤ N, ival vB (g j) (g (j + 1)) ≤ θp)
    (X : Finset ℕ) (hX : X.card ≤ 2) (hlow : ∀ j ≤ N, j ∉ X → θm ≤ ival vB (g j) (g (j + 1)))
    (J : Fin k → ℕ) (hJ : JOK N J) (a : Fin 2)
    (hf : (cellsOf N J a).card + 3 ≤ (cellsOf N J a.rev).card) :
    pieceValue vB (altPiece (gcut k g J).1 a) + (θm - (N + 1) * (θp - θm)) ≤
      pieceValue vB (altPiece (gcut k g J).1 a.rev) := by
  rw [pv_gcut hvB hg J hJ, pv_gcut hvB hg J hJ]
  have hu := sum_upper θp hcB (cellsOf N J a) (cellsOf_sub N J hJ a)
  have hl := sum_lower hvB hδ hg θm hθm X hX hlow (cellsOf N J a.rev) (cellsOf_sub N J hJ a.rev)
  have htot := card_add_rev J hJ a
  have h1 : ((cellsOf N J a).card : ℝ) + 3 ≤ (cellsOf N J a.rev).card := by exact_mod_cast hf
  have h2 : ((cellsOf N J a).card : ℝ) ≤ N + 1 := by
    have : (cellsOf N J a).card ≤ N + 1 := by omega
    exact_mod_cast this
  have h3 : θm * ((cellsOf N J a).card + 1) ≤ θm * ((cellsOf N J a.rev).card - 2) := by
    apply mul_le_mul_of_nonneg_left _ hθm; linarith
  have h4 : ((cellsOf N J a).card : ℝ) * (θp - θm) ≤ (N + 1) * (θp - θm) :=
    mul_le_mul_of_nonneg_right h2 (by linarith)
  nlinarith

/-- **Existence of a good feasible candidate.** -/
theorem grid_exist {k N : ℕ} {g : ℕ → ℝ} {vA vB : ℝ → ℝ} (hvA : IsDensity δ Δ vA)
    (hvB : IsDensity δ Δ vB) (hδ : 0 < δ) (hk : 1 ≤ k) (hg : GridOK N g) (hN : 2 ≤ N)
    (θm θp cA : ℝ) (hθm : 0 < θm) (hθ : θm ≤ θp)
    (hcB : ∀ j ≤ N, ival vB (g j) (g (j + 1)) ≤ θp)
    (X : Finset ℕ) (hX : X.card ≤ 2) (hlow : ∀ j ≤ N, j ∉ X → θm ≤ ival vB (g j) (g (j + 1)))
    (hcA : ∀ j ≤ N, ival vA (g j) (g (j + 1)) ≤ cA)
    (H1 : θp - θm ≤ θm * θp) (H2 : θp - θm ≤ θm)
    (y : CutVec k) (a : Fin 2)
    (hy : pieceValue vB (altPiece y.1 a) ≤ pieceValue vB (altPiece y.1 a.rev)) :
    ∃ J : Fin k → ℕ, JOK N J ∧ (cellsOf N J a).card + 3 ≤ (cellsOf N J a.rev).card ∧
      pieceValue vA (altPiece y.1 a) - (5 * k + 8) * cA ≤ pieceValue vA (altPiece (gcut k g J).1 a) := by
  set J0 := rcut N g y with hJ0
  have hJ0ok : JOK N J0 := rcut_ok g y
  have hcA0 : 0 ≤ cA := (cell_nonneg hvA hδ hg 0).trans (hcA 0 (Nat.zero_le _))
  -- Bob's values
  have htotB : pieceValue vB (altPiece y.1 a) + pieceValue vB (altPiece y.1 a.rev) = 1 := by
    rw [pv_add_rev' y a vB hvB.1, hvB.2.2]
  have eB1 := round_err hvB hδ hg θp hcB y a
  have eB2 := round_err hvB hδ hg θp hcB y a.rev
  have eA := round_err hvA hδ hg cA hcA y a
  rw [abs_le] at eB1 eB2 eA
  rw [pv_gcut hvB hg J0 hJ0ok] at eB1 eB2
  rw [pv_gcut hvA hg J0 hJ0ok] at eA
  set nA := (cellsOf N J0 a).card with hnA
  set nB := (cellsOf N J0 a.rev).card with hnB
  have hl := sum_lower hvB hδ hg θm hθm.le X hX hlow (cellsOf N J0 a) (cellsOf_sub N J0 hJ0ok a)
  have hu := sum_upper θp hcB (cellsOf N J0 a.rev) (cellsOf_sub N J0 hJ0ok a.rev)
  have htot := card_add_rev J0 hJ0ok a
  -- counting
  have hcount : nA ≤ nB + 6 * k + 8 := by
    have i1 : θm * ((nA : ℝ) - 2) ≤ 1 / 2 + 2 * (k + 1) * θp := by linarith
    have i2 : 1 / 2 - 2 * (k + 1) * θp ≤ θp * nB := by nlinarith
    have hθp : 0 < θp := lt_of_lt_of_le hθm hθ
    have key : ((nA : ℝ) - nB) * (θm * θp) < (6 * k + 9) * (θm * θp) := by
      have j1 : (nA : ℝ) * θm * θp ≤ θp * (2 * θm + 1 / 2 + 2 * (k + 1) * θp) := by nlinarith
      have j2 : θm * (1 / 2 - 2 * (k + 1) * θp) ≤ (nB : ℝ) * θm * θp := by nlinarith
      have j3 : 2 * (k + 1) * θp * (θp + θm) ≤ 6 * (k + 1) * (θm * θp) := by
        have : θp + θm ≤ 3 * θm := by linarith
        have h0 : 0 ≤ 2 * ((k : ℝ) + 1) * θp := by positivity
        nlinarith
      have hpos : 0 < θm * θp := mul_pos hθm hθp
      nlinarith
    have hpos : 0 < θm * θp := mul_pos hθm hθp
    have : (nA : ℝ) - nB < 6 * k + 9 := lt_of_mul_lt_mul_right key hpos.le
    have : (nA : ℝ) < nB + 6 * k + 9 := by linarith
    have : nA < nB + 6 * k + 9 := by exact_mod_cast this
    omega
  -- moves
  set d := min nA (3 * k + 6) with hd
  obtain ⟨J, hJ, hsub, hcard⟩ := move_iter hk N a d J0 hJ0ok (min_le_left _ _)
  refine ⟨J, hJ, ?_, ?_⟩
  · have htotJ := card_add_rev J hJ a
    rcases le_total nA (3 * k + 6) with h | h
    · have : d = nA := min_eq_left h
      omega
    · have : d = 3 * k + 6 := min_eq_right h
      omega
  · rw [pv_gcut hvA hg J hJ]
    have hsplit := Finset.sum_sdiff hsub (f := fun j => ival vA (g j) (g (j + 1)))
    have hdiff := sum_upper cA hcA (cellsOf N J0 a \ cellsOf N J a)
      (Finset.sdiff_subset.trans (cellsOf_sub N J0 hJ0ok a))
    have hcd : ((cellsOf N J0 a \ cellsOf N J a).card : ℝ) ≤ 3 * k + 6 := by
      rw [Finset.card_sdiff_of_subset hsub]
      have : d ≤ 3 * k + 6 := min_le_right _ _
      have : nA - (cellsOf N J a).card ≤ 3 * k + 6 := by omega
      exact_mod_cast this
    have : ((cellsOf N J0 a \ cellsOf N J a).card : ℝ) * cA ≤ (3 * k + 6) * cA :=
      mul_le_mul_of_nonneg_right hcd hcA0
    nlinarith

end GridVal

end Aux

end DuelingMultiPieces

namespace DuelingMultiPieces

open MeasureTheory Set

namespace Aux

/-! ### The k-cut learning algorithm (k ≥ 3) -/

/-- Parameters: shift `η`, number of chain blocks `Nm`, search depth `L`, repetitions `R`. -/
structure PK where
  η : ℝ
  Nm : ℕ
  L : ℕ
  R : ℕ

/-- Clamp to `[0,1]`. -/
noncomputable def cl01 (x : ℝ) : ℝ := max 0 (min x 1)

lemma cl01_mem (x : ℝ) : cl01 x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

lemma cl01_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : cl01 x = x := by
  unfold cl01; rw [min_eq_left hx.2, max_eq_right hx.1]

/-- The sequence `A, B, C, 1, 1, …` used by `mk3`. -/
noncomputable def seq3 (A B C : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then A else if n = 1 then B else if n = 2 then C else 1

lemma seq3_mono {A B C : ℝ} (h1 : A ≤ B) (h2 : B ≤ C) (h3 : C ≤ 1) : Monotone (seq3 A B C) := by
  apply monotone_nat_of_le_succ
  intro n
  unfold seq3
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with h | h | h | h
  · subst h; simp [h1]
  · subst h; simp [h2]
  · subst h; simp [h3]
  · simp [show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega]

/-- The 3-cut vector `(a, b, c, 1, …, 1)`, clamped and sorted. -/
noncomputable def mk3 (k : ℕ) (a b c : ℝ) : CutVec k :=
  ⟨fun m => seq3 (cl01 a) (max (cl01 a) (cl01 b)) (max (max (cl01 a) (cl01 b)) (cl01 c)) m.val, by
    have hA := cl01_mem a
    have hB := cl01_mem b
    have hC := cl01_mem c
    have hm := seq3_mono (A := cl01 a) (B := max (cl01 a) (cl01 b))
      (C := max (max (cl01 a) (cl01 b)) (cl01 c)) (le_max_left _ _) (le_max_left _ _)
      (max_le (max_le hA.2 hB.2) hC.2)
    refine ⟨fun i j hij => hm (show i.val ≤ j.val from hij), fun i => ?_⟩
    dsimp only
    unfold seq3
    split_ifs
    · exact hA
    · exact ⟨hA.1.trans (le_max_left _ _), max_le hA.2 hB.2⟩
    · exact ⟨hA.1.trans ((le_max_left _ _).trans (le_max_left _ _)), max_le (max_le hA.2 hB.2) hC.2⟩
    · exact ⟨zero_le_one, le_rfl⟩⟩

/-- Majority: bin `pb` chosen in more than half of the `R` rounds of step `q`. -/
def majK (R : ℕ) (ans : ℕ → Fin 2) (pb : Fin 2) (q : ℕ) : Bool :=
  decide (R < 2 * ((Finset.range R).filter (fun r => ans (q * R + r) = pb)).card)

/-- Binary search over `[s, e]` with steps `base, base+1, …`. -/
noncomputable def bsrch (R : ℕ) (ans : ℕ → Fin 2) (pb : Fin 2) (base : ℕ) (s e : ℝ) : ℕ → ℝ × ℝ
  | 0 => (s, e)
  | n + 1 =>
    let lh := bsrch R ans pb base s e n
    if majK R ans pb (base + n) then (lh.1, (lh.1 + lh.2) / 2) else ((lh.1 + lh.2) / 2, lh.2)

/-- The approximate median (block `0`). -/
noncomputable def med (p : PK) (ans : ℕ → Fin 2) : ℝ := (bsrch p.R ans 0 0 0 1 p.L).2

/-- The left reference point `x₀`. -/
noncomputable def xz (p : PK) (ans : ℕ → Fin 2) : ℝ := max (med p ans - p.η) 0

/-- The right reference point `x₂` (block `1`). -/
noncomputable def xt (p : PK) (ans : ℕ → Fin 2) : ℝ := (bsrch p.R ans 0 p.L (med p ans) 1 p.L).2

/-- The chain points (block `j + 2` computes point `j + 1`). -/
noncomputable def pt (p : PK) (ans : ℕ → Fin 2) : ℕ → ℝ
  | 0 => 0
  | j + 1 =>
    if pt p ans j < xz p ans then (bsrch p.R ans 1 ((j + 2) * p.L) (pt p ans j) (xz p ans) p.L).2
    else (bsrch p.R ans 0 ((j + 2) * p.L) (pt p ans j) 1 p.L).2

/-- Block data: positive bin, start, end. -/
noncomputable def blkS (p : PK) (ans : ℕ → Fin 2) (b : ℕ) : Fin 2 × ℝ × ℝ :=
  if b = 0 then (0, 0, 1)
  else if b = 1 then (0, med p ans, 1)
  else if pt p ans (b - 2) < xz p ans then (1, pt p ans (b - 2), xz p ans)
  else (0, pt p ans (b - 2), 1)

/-- Block query. -/
noncomputable def blkQ (k : ℕ) (p : PK) (ans : ℕ → Fin 2) (b : ℕ) (z : ℝ) : CutVec k :=
  if b = 0 then mk3 k z 1 1
  else if b = 1 then mk3 k (xz p ans) (med p ans) z
  else if pt p ans (b - 2) < xz p ans then mk3 k (pt p ans (b - 2)) z (xt p ans)
  else mk3 k (xz p ans) (pt p ans (b - 2)) z

/-- Search state of block `b` after `n` steps. -/
noncomputable def bst' (p : PK) (ans : ℕ → Fin 2) (b n : ℕ) : ℝ × ℝ :=
  bsrch p.R ans (blkS p ans b).1 (b * p.L) (blkS p ans b).2.1 (blkS p ans b).2.2 n

/-- Exploration length. -/
def EK (p : PK) : ℕ := (p.Nm + 2) * p.L * p.R

/-- The cut in exploration round `t`. -/
noncomputable def explK (k : ℕ) (p : PK) (ans : ℕ → Fin 2) (t : ℕ) : CutVec k :=
  blkQ k p ans (t / p.R / p.L)
    (((bst' p ans (t / p.R / p.L) (t / p.R % p.L)).1 +
      (bst' p ans (t / p.R / p.L) (t / p.R % p.L)).2) / 2)

/-- Grid size: last chain point below `1`. -/
noncomputable def gN (p : PK) (ans : ℕ → Fin 2) : ℕ := by
  classical exact Nat.findGreatest (fun j => pt p ans j < 1) p.Nm

/-- Feasibility of an index cut. -/
def FeasK {k : ℕ} (N : ℕ) (J : Fin k → ℕ) (a : Fin 2) : Prop :=
  JOK N J ∧ (cellsOf N J a).card + 3 ≤ (cellsOf N J a.rev).card

/-- Candidate value. -/
noncomputable def candK (k : ℕ) (p : PK) (vA : ℝ → ℝ) (ans : ℕ → Fin 2)
    (c : (Fin k → Fin (p.Nm + 1)) × Fin 2) : ℝ := by
  classical
  exact if FeasK (gN p ans) (fun m => (c.1 m : ℕ)) c.2 then
    pieceValue vA (altPiece (gcut k (pt p ans) (fun m => (c.1 m : ℕ))).1 c.2) else -1

lemma candK_nonempty (k : ℕ) (p : PK) :
    (Finset.univ : Finset ((Fin k → Fin (p.Nm + 1)) × Fin 2)).Nonempty :=
  ⟨(fun _ => 0, 0), Finset.mem_univ _⟩

/-- The best candidate. -/
noncomputable def bestK (k : ℕ) (p : PK) (vA : ℝ → ℝ) (ans : ℕ → Fin 2) :
    (Fin k → Fin (p.Nm + 1)) × Fin 2 :=
  Classical.choose (Finset.exists_max_image _ (candK k p vA ans) (candK_nonempty k p))

lemma bestK_spec (k : ℕ) (p : PK) (vA : ℝ → ℝ) (ans : ℕ → Fin 2)
    (c : (Fin k → Fin (p.Nm + 1)) × Fin 2) : candK k p vA ans c ≤ candK k p vA ans (bestK k p vA ans) :=
  (Classical.choose_spec (Finset.exists_max_image _ (candK k p vA ans) (candK_nonempty k p))).2 c
    (Finset.mem_univ _)

/-- The exploitation cut. -/
noncomputable def explt (k : ℕ) (p : PK) (vA : ℝ → ℝ) (ans : ℕ → Fin 2) : CutVec k :=
  gcut k (pt p ans) (fun m => ((bestK k p vA ans).1 m : ℕ))

/-- **The algorithm.** -/
noncomputable def algK (P : ℕ → PK) (k : ℕ) (vA : ℝ → ℝ) : AliceStrategy (kCutGame k) := fun T h =>
  if h.length < EK (P T) then explK k (P T) (restr h.length (binAt h)) h.length
  else explt k (P T) vA (restr (EK (P T)) (binAt h))

/-! ### Congruence -/

lemma majK_congr (R : ℕ) (ans ans' : ℕ → Fin 2) (pb : Fin 2) (q : ℕ)
    (h : ∀ j < (q + 1) * R, ans j = ans' j) : majK R ans pb q = majK R ans' pb q := by
  unfold majK
  have : (Finset.range R).filter (fun r => ans (q * R + r) = pb) =
      (Finset.range R).filter (fun r => ans' (q * R + r) = pb) := by
    apply Finset.filter_congr
    intro r hr
    rw [Finset.mem_range] at hr
    rw [h _ (by nlinarith)]
  rw [this]

lemma bsrch_congr (R : ℕ) (ans ans' : ℕ → Fin 2) (pb : Fin 2) (base : ℕ) (s e : ℝ) (n : ℕ)
    (h : ∀ j < (base + n) * R, ans j = ans' j) : bsrch R ans pb base s e n = bsrch R ans' pb base s e n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [bsrch]
    rw [ih (fun j hj => h j (by nlinarith)),
      majK_congr R ans ans' pb _ (fun j hj => h j (by nlinarith))]

lemma med_congr (p : PK) (ans ans' : ℕ → Fin 2) (h : ∀ j < p.L * p.R, ans j = ans' j) :
    med p ans = med p ans' := by
  unfold med; rw [bsrch_congr _ ans ans' _ _ _ _ _ (fun j hj => h j (by simpa using hj))]

lemma xz_congr (p : PK) (ans ans' : ℕ → Fin 2) (h : ∀ j < p.L * p.R, ans j = ans' j) :
    xz p ans = xz p ans' := by
  unfold xz; rw [med_congr p ans ans' h]

lemma xt_congr (p : PK) (ans ans' : ℕ → Fin 2) (h : ∀ j < 2 * p.L * p.R, ans j = ans' j) :
    xt p ans = xt p ans' := by
  unfold xt
  rw [med_congr p ans ans' (fun j hj => h j (by nlinarith)),
    bsrch_congr _ ans ans' _ _ _ _ _ (fun j hj => h j (by nlinarith))]

lemma pt_congr (p : PK) (ans ans' : ℕ → Fin 2) (j : ℕ)
    (h : ∀ i < (j + 2) * p.L * p.R, ans i = ans' i) : pt p ans j = pt p ans' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hz := xz_congr p ans ans' (fun i hi => h i (by nlinarith))
    have hp := ih (fun i hi => h i (by nlinarith))
    simp only [pt]
    rw [hz, hp, bsrch_congr _ ans ans' _ _ _ _ _ (fun i hi => h i (by nlinarith)),
      bsrch_congr _ ans ans' 0 _ _ _ _ (fun i hi => h i (by nlinarith))]

lemma blkS_congr (p : PK) (ans ans' : ℕ → Fin 2) (b : ℕ) (hb : 1 ≤ b ∨ b = 0)
    (h : ∀ i < b * p.L * p.R, ans i = ans' i) : blkS p ans b = blkS p ans' b := by
  unfold blkS
  by_cases h0 : b = 0
  · simp [h0]
  by_cases h1 : b = 1
  · subst h1; simp only [one_ne_zero, if_false, if_true]
    rw [med_congr p ans ans' (fun i hi => h i (by simpa using hi))]
  rw [if_neg h0, if_neg h1, if_neg h0, if_neg h1]
  have hz := xz_congr p ans ans' (fun i hi => h i (by
    have : 2 ≤ b := by omega
    nlinarith))
  have hp := pt_congr p ans ans' (b - 2) (fun i hi => h i (by
    have : b - 2 + 2 = b := by omega
    rw [this] at hi; exact hi))
  rw [hz, hp]

lemma blkQ_congr (k : ℕ) (p : PK) (ans ans' : ℕ → Fin 2) (b : ℕ) (z : ℝ)
    (h : ∀ i < b * p.L * p.R, ans i = ans' i) : blkQ k p ans b z = blkQ k p ans' b z := by
  unfold blkQ
  by_cases h0 : b = 0
  · simp [h0]
  by_cases h1 : b = 1
  · subst h1; simp only [one_ne_zero, if_false, if_true]
    rw [med_congr p ans ans' (fun i hi => h i (by simpa using hi)),
      xz_congr p ans ans' (fun i hi => h i (by simpa using hi))]
  rw [if_neg h0, if_neg h1, if_neg h0, if_neg h1]
  have h2 : 2 ≤ b := by omega
  have hz := xz_congr p ans ans' (fun i hi => h i (by nlinarith))
  have ht := xt_congr p ans ans' (fun i hi => h i (by nlinarith))
  have hp := pt_congr p ans ans' (b - 2) (fun i hi => h i (by
    have : b - 2 + 2 = b := by omega
    rw [this] at hi; exact hi))
  rw [hz, hp, ht]

lemma bst'_congr (p : PK) (ans ans' : ℕ → Fin 2) (b n : ℕ)
    (h : ∀ i < (b * p.L + n) * p.R, ans i = ans' i) : bst' p ans b n = bst' p ans' b n := by
  unfold bst'
  have hS : blkS p ans b = blkS p ans' b := blkS_congr p ans ans' b (by omega)
    (fun i hi => h i (by nlinarith))
  rw [hS, bsrch_congr _ ans ans' _ _ _ _ _ h]

lemma explK_restr (k : ℕ) (p : PK) (ans : ℕ → Fin 2) (t : ℕ) :
    explK k p (restr t ans) t = explK k p ans t := by
  have hq : (t / p.R / p.L * p.L + t / p.R % p.L) = t / p.R := Nat.div_add_mod' _ _
  have h2 : t / p.R * p.R ≤ t := Nat.div_mul_le_self t p.R
  have hagree : ∀ i < (t / p.R / p.L * p.L + t / p.R % p.L) * p.R, restr t ans i = ans i := by
    intro i hi
    unfold restr
    rw [if_pos]
    rw [hq] at hi
    omega
  unfold explK
  rw [bst'_congr p (restr t ans) ans _ _ hagree,
    blkQ_congr k p (restr t ans) ans _ _ (fun i hi => hagree i (lt_of_lt_of_le hi
      (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))))]

/-- Alice's action in the actual play. -/
lemma algK_act (P : ℕ → PK) (k : ℕ) (vA : ℝ → ℝ) (SB : BobStrategy (kCutGame k)) (T t : ℕ) :
    aliceAct (kCutGame k) (algK P k vA) SB T t =
      if t < EK (P T) then explK k (P T) (fun j => bobBin (kCutGame k) (algK P k vA) SB T j) t
      else explt k (P T) vA (restr (EK (P T)) (fun j => bobBin (kCutGame k) (algK P k vA) SB T j)) := by
  have key : ∀ h : List ((kCutGame k).Act × Fin 2), algK P k vA T h =
      if h.length < EK (P T) then explK k (P T) (restr h.length (binAt h)) h.length
      else explt k (P T) vA (restr (EK (P T)) (binAt h)) := fun h => rfl
  rw [show aliceAct (kCutGame k) (algK P k vA) SB T t =
    algK P k vA T (history (kCutGame k) (algK P k vA) SB T t) from rfl, key, history_length]
  split_ifs with h
  · rw [restr_history _ _ _ T t t le_rfl, explK_restr]
  · rw [restr_history _ _ _ T t _ (by omega)]

/-- The exploration round `((bL + n) R + r)` plays the block query at the search midpoint. -/
lemma explK_eq (k : ℕ) (p : PK) (ans : ℕ → Fin 2) (b n r : ℕ) (hn : n < p.L) (hr : r < p.R) :
    explK k p ans ((b * p.L + n) * p.R + r) =
      blkQ k p ans b (((bst' p ans b n).1 + (bst' p ans b n).2) / 2) := by
  unfold explK
  have hR : 0 < p.R := by omega
  have hL : 0 < p.L := by omega
  have hq : ((b * p.L + n) * p.R + r) / p.R = b * p.L + n := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR, Nat.div_eq_of_lt hr, zero_add]
  have h1 : (b * p.L + n) / p.L = b := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hn, zero_add]
  have h2 : (b * p.L + n) % p.L = n := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hn]
  rw [hq, h1, h2]

end Aux

end DuelingMultiPieces

namespace DuelingMultiPieces

open MeasureTheory Set

namespace Aux

variable {δ Δ : ℝ}

/-! ### Values of the 3-cut partition -/

lemma cutPt_mk3 (k : ℕ) (hk : 3 ≤ k) {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ 1) (i : ℕ) :
    cutPt (mk3 k a b c).1 i =
      if i = 0 then 0 else if i = 1 then a else if i = 2 then b else if i = 3 then c else 1 := by
  have e1 : cl01 a = a := cl01_of_mem ⟨ha, hab.trans (hbc.trans hc)⟩
  have e2 : cl01 b = b := cl01_of_mem ⟨ha.trans hab, hbc.trans hc⟩
  have e3 : cl01 c = c := cl01_of_mem ⟨ha.trans (hab.trans hbc), hc⟩
  unfold cutPt mk3
  simp only [e1, e2, e3, max_eq_right hab, max_eq_right hbc]
  by_cases h0 : i = 0
  · simp [h0]
  rw [dif_neg h0, if_neg h0]
  by_cases hi : i ≤ k
  · rw [dif_pos hi]
    unfold seq3
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i by omega) with h | h | h | h
    · subst h; simp
    · subst h; simp
    · subst h; simp
    · simp [show i - 1 ≠ 0 by omega, show i - 1 ≠ 1 by omega, show i - 1 ≠ 2 by omega,
        show i ≠ 1 by omega, show i ≠ 2 by omega, show i ≠ 3 by omega]
  · rw [dif_neg hi]
    simp [show i ≠ 1 by omega, show i ≠ 2 by omega, show i ≠ 3 by omega]

lemma pv_mk3 {v : ℝ → ℝ} (hv : IsDensity δ Δ v) (k : ℕ) (hk : 3 ≤ k) {a b c : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 1) :
    pieceValue v (altPiece (mk3 k a b c).1 0) = ival v 0 a + ival v b c ∧
      pieceValue v (altPiece (mk3 k a b c).1 1) = 1 - (ival v 0 a + ival v b c) := by
  have h0 : pieceValue v (altPiece (mk3 k a b c).1 0) = ival v 0 a + ival v b c := by
    rw [pv_eq_sum hv]
    simp only [cutPt_mk3 k hk ha hab hbc hc]
    rw [← Finset.sum_subset (s₁ := {0, 2})]
    · rw [Finset.sum_pair (by norm_num)]
      simp only [show (0 : ℕ) + 1 = 1 by rfl, show (2 : ℕ) + 1 = 3 by rfl]
      norm_num
      have := ival_add hv (a := 0) (b := b) (c := c) ⟨le_rfl, zero_le_one⟩
        ⟨ha.trans hab, hbc.trans hc⟩ ⟨ha.trans (hab.trans hbc), hc⟩
      rw [ival_self]
      linarith
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      simp only [Finset.mem_filter, Finset.mem_range, Fin.val_zero]
      rcases hi with h | h <;> subst h <;> omega
    · intro i hi hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp only [Finset.mem_filter, Finset.mem_range, Fin.val_zero] at hi
      have h4 : 4 ≤ i := by omega
      simp [show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega, show i ≠ 3 by omega,
        show i + 1 ≠ 0 by omega, show i + 1 ≠ 1 by omega, show i + 1 ≠ 2 by omega,
        show i + 1 ≠ 3 by omega]
  refine ⟨h0, ?_⟩
  have := pieceValue_add (mk3 k a b c) v hv.1
  rw [hv.2.2] at this
  linarith

/-! ### Arithmetic of the binary search -/

lemma bsrch_arith (R : ℕ) (ans : ℕ → Fin 2) (pb : Fin 2) (base : ℕ) {s e : ℝ} (hse : s ≤ e)
    (n : ℕ) :
    s ≤ (bsrch R ans pb base s e n).1 ∧
      (bsrch R ans pb base s e n).1 ≤ (bsrch R ans pb base s e n).2 ∧
      (bsrch R ans pb base s e n).2 ≤ e ∧
      (bsrch R ans pb base s e n).2 - (bsrch R ans pb base s e n).1 = (e - s) / 2 ^ n := by
  induction n with
  | zero => simp [bsrch, hse]
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have hp : (e - s) / 2 ^ (n + 1) = (e - s) / 2 ^ n / 2 := by rw [pow_succ]; ring
    simp only [bsrch]
    split_ifs
    · refine ⟨h1, by linarith, by linarith, ?_⟩
      rw [hp, ← h4]; ring
    · refine ⟨by linarith, by linarith, h3, ?_⟩
      rw [hp, ← h4]; ring

/-! ### One robust step (any game) -/

lemma step_gen {G : CakeGame} (vB : ℝ → ℝ) (SA : AliceStrategy G) (SB : BobStrategy G)
    (T q R : ℕ) (hR : 1 ≤ R) (hq : (q + 1) * R ≤ T) (a : G.Act)
    (ha : ∀ r < R, aliceAct G SA SB T (q * R + r) = a) (pb : Fin 2) :
    (majK R (fun j => bobBin G SA SB T j) pb q = true →
      -(2 * (regB G vB SA SB T / R)) ≤
        pieceValue vB (G.pieces a pb) - pieceValue vB (G.pieces a pb.rev)) ∧
    (majK R (fun j => bobBin G SA SB T j) pb q = false →
      pieceValue vB (G.pieces a pb) - pieceValue vB (G.pieces a pb.rev) ≤
        2 * (regB G vB SA SB T / R)) := by
  set B := regB G vB SA SB T with hB
  set V1 := pieceValue vB (G.pieces a pb)
  set V2 := pieceValue vB (G.pieces a pb.rev)
  have hB0 : 0 ≤ B := regB_nonneg _ _ _ _
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hsub : ∀ S : Finset ℕ, S ⊆ Finset.range R →
      ∑ r ∈ S, termB vB SA SB T (q * R + r) ≤ B := by
    intro S hS
    rw [← Finset.sum_image (f := fun t => termB vB SA SB T t)
      (fun x _ y _ h => by simpa using h)]
    apply sum_termB_le
    intro t ht
    simp only [Finset.mem_image] at ht
    obtain ⟨r, hr, rfl⟩ := ht
    have := Finset.mem_range.1 (hS hr)
    rw [Finset.mem_range]; nlinarith
  have hterm : ∀ r < R, ∀ b : Fin 2, bobBin G SA SB T (q * R + r) = b →
      pieceValue vB (G.pieces a b.rev) - pieceValue vB (G.pieces a b) ≤
        termB vB SA SB T (q * R + r) := by
    intro r hr b hb
    unfold termB bobUtil
    rw [hb, ha r hr]
    have : pieceValue vB (G.pieces a b.rev) ≤
        max (pieceValue vB (G.pieces a 0)) (pieceValue vB (G.pieces a 1)) := by
      generalize b.rev = c
      fin_cases c
      · exact le_max_left _ _
      · exact le_max_right _ _
    linarith
  have hother : ∀ b : Fin 2, b ≠ pb → b = pb.rev := by
    intro b hb
    fin_cases b <;> fin_cases pb <;> simp_all
  set S1 := (Finset.range R).filter (fun r => bobBin G SA SB T (q * R + r) = pb)
  set S0 := (Finset.range R).filter (fun r => ¬ bobBin G SA SB T (q * R + r) = pb)
  have hcard : S1.card + S0.card = R := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
  have hmaj : majK R (fun j => bobBin G SA SB T j) pb q = decide (R < 2 * S1.card) := rfl
  set τ := B / R
  have h3 : τ * R = B := div_mul_cancel₀ B hRpos.ne'
  have hτ0 : 0 ≤ τ := div_nonneg hB0 hRpos.le
  constructor
  · intro h
    rw [hmaj, decide_eq_true_iff] at h
    have hsum : (S1.card : ℝ) * (V2 - V1) ≤ B := by
      calc (S1.card : ℝ) * (V2 - V1) = ∑ r ∈ S1, (V2 - V1) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ r ∈ S1, termB vB SA SB T (q * R + r) := by
          apply Finset.sum_le_sum
          intro r hr
          simp only [S1, Finset.mem_filter, Finset.mem_range] at hr
          exact hterm r hr.1 pb hr.2
        _ ≤ B := hsub S1 (Finset.filter_subset _ _)
    have hc : (R : ℝ) < 2 * S1.card := by exact_mod_cast h
    by_contra hcon
    push Not at hcon
    have h5 := mul_lt_mul_of_pos_left (show 2 * τ < V2 - V1 by linarith)
      (show (0 : ℝ) < S1.card by linarith)
    have h6 := mul_le_mul_of_nonneg_right hc.le hτ0
    nlinarith
  · intro h
    rw [hmaj, decide_eq_false_iff_not, not_lt] at h
    have hsum : (S0.card : ℝ) * (V1 - V2) ≤ B := by
      calc (S0.card : ℝ) * (V1 - V2) = ∑ r ∈ S0, (V1 - V2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ r ∈ S0, termB vB SA SB T (q * R + r) := by
          apply Finset.sum_le_sum
          intro r hr
          simp only [S0, Finset.mem_filter, Finset.mem_range] at hr
          have := hterm r hr.1 pb.rev (hother _ hr.2)
          rw [Fin.rev_rev] at this
          exact this
        _ ≤ B := hsub S0 (Finset.filter_subset _ _)
    have hc : (R : ℝ) ≤ 2 * S0.card := by
      have : R ≤ 2 * S0.card := by omega
      exact_mod_cast this
    by_contra hcon
    push Not at hcon
    have h5 := mul_lt_mul_of_pos_left (show 2 * τ < V1 - V2 by linarith)
      (show (0 : ℝ) < S0.card by linarith)
    have h6 := mul_le_mul_of_nonneg_right hc hτ0
    nlinarith

/-! ### The search invariant -/

/-- Invariant of a search over `[s,e]` aiming at value `θ` (tolerance `τ`). -/
def KInv (vB : ℝ → ℝ) (s e θ τ : ℝ) (n : ℕ) (lh : ℝ × ℝ) : Prop :=
  s ≤ lh.1 ∧ lh.1 ≤ lh.2 ∧ lh.2 ≤ e ∧ lh.2 - lh.1 = (e - s) / 2 ^ n ∧
    ival vB s lh.1 ≤ θ + τ ∧ (lh.2 = e ∨ θ - τ ≤ ival vB s lh.2)

lemma bsrch_inv (vB : ℝ → ℝ) (R : ℕ) (ans : ℕ → Fin 2) (pb : Fin 2) (base L : ℕ) {s e θ τ : ℝ}
    (hse : s ≤ e) (hθ : 0 ≤ θ + τ)
    (hstep : ∀ n < L,
      (majK R ans pb (base + n) = true →
        θ - τ ≤ ival vB s (((bsrch R ans pb base s e n).1 + (bsrch R ans pb base s e n).2) / 2)) ∧
      (majK R ans pb (base + n) = false →
        ival vB s (((bsrch R ans pb base s e n).1 + (bsrch R ans pb base s e n).2) / 2) ≤ θ + τ)) :
    ∀ n ≤ L, KInv vB s e θ τ n (bsrch R ans pb base s e n) := by
  intro n hn
  induction n with
  | zero =>
    show KInv vB s e θ τ 0 (s, e)
    unfold KInv
    dsimp only
    refine ⟨le_rfl, hse, le_rfl, by simp, by rw [ival_self]; exact hθ, Or.inl rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (by omega)
    obtain ⟨hT, hF⟩ := hstep n (by omega)
    have hp : (e - s) / 2 ^ (n + 1) = (e - s) / 2 ^ n / 2 := by rw [pow_succ]; ring
    simp only [bsrch]
    split_ifs with hm
    · refine ⟨h1, by linarith, by linarith, ?_, h5, Or.inr (hT hm)⟩
      rw [hp, ← h4]; ring
    · refine ⟨by linarith, by linarith, h3, ?_, hF (by simpa using hm), h6⟩
      rw [hp, ← h4]; ring

/-- Outcome of a complete search. -/
lemma kinv_out {vB : ℝ → ℝ} (hvB : IsDensity δ Δ vB) {s e θ τ : ℝ} {L : ℕ} {lh : ℝ × ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (he : e ≤ 1) (hinv : KInv vB s e θ τ L lh) :
    s ≤ lh.2 ∧ lh.2 ≤ e ∧ ival vB s lh.2 ≤ θ + τ + Δ / 2 ^ L ∧
      (lh.2 = e ∨ θ - τ ≤ ival vB s lh.2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hinv
  refine ⟨h1.trans h2, h3, ?_, h6⟩
  have hlo : lh.1 ∈ Icc (0 : ℝ) 1 := ⟨hs.1.trans h1, h2.trans (h3.trans he)⟩
  have hhi : lh.2 ∈ Icc (0 : ℝ) 1 := ⟨hs.1.trans (h1.trans h2), h3.trans he⟩
  rw [← ival_add hvB hs hlo hhi]
  have hu := ival_upper hvB hlo hhi h2
  have hΔ : 0 ≤ Δ := by linarith [dens_one_le_Delta hvB]
  have hes : (e - s) / 2 ^ L ≤ 1 / 2 ^ L := by
    apply div_le_div_of_nonneg_right _ (by positivity); linarith [hs.1]
  have : Δ * (lh.2 - lh.1) ≤ Δ / 2 ^ L := by
    rw [h4]
    calc Δ * ((e - s) / 2 ^ L) ≤ Δ * (1 / 2 ^ L) := mul_le_mul_of_nonneg_left hes hΔ
      _ = Δ / 2 ^ L := by ring
  linarith

end Aux

end DuelingMultiPieces

namespace DuelingMultiPieces

open MeasureTheory Set

namespace Aux

variable {δ Δ : ℝ}

/-! ### Pure arithmetic of the chain -/

lemma med_mem (p : PK) (ans : ℕ → Fin 2) : med p ans ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2, h3, _⟩ := bsrch_arith p.R ans 0 0 (zero_le_one (α := ℝ)) p.L
  unfold med; exact ⟨h1.trans h2, h3⟩

lemma xz_mem (p : PK) (ans : ℕ → Fin 2) (hη : 0 ≤ p.η) : 0 ≤ xz p ans ∧ xz p ans ≤ med p ans := by
  unfold xz
  exact ⟨le_max_right _ _, max_le (by linarith) (med_mem p ans).1⟩

lemma xt_mem (p : PK) (ans : ℕ → Fin 2) : med p ans ≤ xt p ans ∧ xt p ans ≤ 1 := by
  obtain ⟨h1, h2, h3, _⟩ := bsrch_arith p.R ans 0 p.L (med_mem p ans).2 p.L
  unfold xt; exact ⟨h1.trans h2, h3⟩

lemma pt_succ_def (p : PK) (ans : ℕ → Fin 2) (j : ℕ) :
    pt p ans (j + 1) = if pt p ans j < xz p ans then
      (bsrch p.R ans 1 ((j + 2) * p.L) (pt p ans j) (xz p ans) p.L).2
    else (bsrch p.R ans 0 ((j + 2) * p.L) (pt p ans j) 1 p.L).2 := rfl

lemma pt_arith (p : PK) (ans : ℕ → Fin 2) (hη : 0 ≤ p.η) (j : ℕ) :
    pt p ans j ∈ Icc (0 : ℝ) 1 ∧ pt p ans j ≤ pt p ans (j + 1) ∧
      (pt p ans j < xz p ans → pt p ans (j + 1) ≤ xz p ans) ∧ pt p ans (j + 1) ≤ 1 := by
  have hz := xz_mem p ans hη
  have hm := med_mem p ans
  have key : ∀ j, pt p ans j ∈ Icc (0 : ℝ) 1 := by
    intro j
    induction j with
    | zero => exact ⟨le_rfl, zero_le_one⟩
    | succ j ih =>
      rw [pt_succ_def]
      split_ifs with h
      · obtain ⟨h1, h2, h3, _⟩ := bsrch_arith p.R ans 1 ((j + 2) * p.L) h.le p.L
        exact ⟨ih.1.trans (h1.trans h2), h3.trans (hz.2.trans hm.2)⟩
      · obtain ⟨h1, h2, h3, _⟩ := bsrch_arith p.R ans 0 ((j + 2) * p.L) ih.2 p.L
        exact ⟨ih.1.trans (h1.trans h2), h3⟩
  refine ⟨key j, ?_, ?_, (key (j + 1)).2⟩
  · rw [pt_succ_def]
    split_ifs with h
    · obtain ⟨h1, h2, _, _⟩ := bsrch_arith p.R ans 1 ((j + 2) * p.L) h.le p.L
      exact h1.trans h2
    · obtain ⟨h1, h2, _, _⟩ := bsrch_arith p.R ans 0 ((j + 2) * p.L) (key j).2 p.L
      exact h1.trans h2
  · intro h
    rw [pt_succ_def, if_pos h]
    exact (bsrch_arith p.R ans 1 ((j + 2) * p.L) h.le p.L).2.2.1

lemma pt_mono (p : PK) (ans : ℕ → Fin 2) (hη : 0 ≤ p.η) : Monotone (pt p ans) :=
  monotone_nat_of_le_succ (fun j => (pt_arith p ans hη j).2.1)

/-! ### Block bookkeeping -/

lemma blkS_zero (p : PK) (ans : ℕ → Fin 2) : blkS p ans 0 = (0, 0, 1) := by simp [blkS]

lemma blkS_one (p : PK) (ans : ℕ → Fin 2) : blkS p ans 1 = (0, med p ans, 1) := by simp [blkS]

lemma blkS_two (p : PK) (ans : ℕ → Fin 2) (j : ℕ) : blkS p ans (j + 2) =
    if pt p ans j < xz p ans then (1, pt p ans j, xz p ans) else (0, pt p ans j, 1) := by
  simp [blkS]

lemma blkQ_zero (k : ℕ) (p : PK) (ans : ℕ → Fin 2) (z : ℝ) : blkQ k p ans 0 z = mk3 k z 1 1 := by
  simp [blkQ]

lemma blkQ_one (k : ℕ) (p : PK) (ans : ℕ → Fin 2) (z : ℝ) :
    blkQ k p ans 1 z = mk3 k (xz p ans) (med p ans) z := by simp [blkQ]

lemma blkQ_two (k : ℕ) (p : PK) (ans : ℕ → Fin 2) (j : ℕ) (z : ℝ) : blkQ k p ans (j + 2) z =
    if pt p ans j < xz p ans then mk3 k (pt p ans j) z (xt p ans)
    else mk3 k (xz p ans) (pt p ans j) z := by simp [blkQ]

lemma med_eq (p : PK) (ans : ℕ → Fin 2) : med p ans = (bst' p ans 0 p.L).2 := by
  unfold med bst'; rw [blkS_zero]; simp

lemma xt_eq (p : PK) (ans : ℕ → Fin 2) : xt p ans = (bst' p ans 1 p.L).2 := by
  unfold xt bst'; rw [blkS_one]; simp

lemma pt_eq (p : PK) (ans : ℕ → Fin 2) (j : ℕ) : pt p ans (j + 1) = (bst' p ans (j + 2) p.L).2 := by
  unfold bst'; rw [blkS_two, pt_succ_def]
  split_ifs <;> rfl

/-! ### The run -/

/-- The recorded answers of the play (restricted to the exploration phase). -/
noncomputable def ansK (P : ℕ → PK) (k : ℕ) (vA : ℝ → ℝ) (SB : BobStrategy (kCutGame k)) (T : ℕ) :
    ℕ → Fin 2 :=
  restr (EK (P T)) (fun j => bobBin (kCutGame k) (algK P k vA) SB T j)

lemma step_K (P : ℕ → PK) (k : ℕ) (vA vB : ℝ → ℝ) (SB : BobStrategy (kCutGame k)) (T : ℕ)
    (hR : 1 ≤ (P T).R) (hE : EK (P T) ≤ T) (b n : ℕ) (hb : b < (P T).Nm + 2) (hn : n < (P T).L) :
    (majK (P T).R (ansK P k vA SB T) (blkS (P T) (ansK P k vA SB T) b).1 (b * (P T).L + n) = true →
      -(2 * (regB (kCutGame k) vB (algK P k vA) SB T / (P T).R)) ≤
        pieceValue vB (altPiece (blkQ k (P T) (ansK P k vA SB T) b
          (((bst' (P T) (ansK P k vA SB T) b n).1 + (bst' (P T) (ansK P k vA SB T) b n).2) / 2)).1
          (blkS (P T) (ansK P k vA SB T) b).1) -
        pieceValue vB (altPiece (blkQ k (P T) (ansK P k vA SB T) b
          (((bst' (P T) (ansK P k vA SB T) b n).1 + (bst' (P T) (ansK P k vA SB T) b n).2) / 2)).1
          (blkS (P T) (ansK P k vA SB T) b).1.rev)) ∧
    (majK (P T).R (ansK P k vA SB T) (blkS (P T) (ansK P k vA SB T) b).1 (b * (P T).L + n) = false →
      pieceValue vB (altPiece (blkQ k (P T) (ansK P k vA SB T) b
          (((bst' (P T) (ansK P k vA SB T) b n).1 + (bst' (P T) (ansK P k vA SB T) b n).2) / 2)).1
          (blkS (P T) (ansK P k vA SB T) b).1) -
        pieceValue vB (altPiece (blkQ k (P T) (ansK P k vA SB T) b
          (((bst' (P T) (ansK P k vA SB T) b n).1 + (bst' (P T) (ansK P k vA SB T) b n).2) / 2)).1
          (blkS (P T) (ansK P k vA SB T) b).1.rev) ≤
        2 * (regB (kCutGame k) vB (algK P k vA) SB T / (P T).R)) := by
  set a' := ansK P k vA SB T with ha'
  set ans := fun j => bobBin (kCutGame k) (algK P k vA) SB T j with hans
  set p := P T with hp
  have hag : ∀ j < EK p, a' j = ans j := fun j hj => by
    rw [ha']; unfold ansK restr; rw [← hp, if_pos hj]
  have hq1 : (b * p.L + n + 1) * p.R ≤ EK p := by
    unfold EK
    apply Nat.mul_le_mul_right
    nlinarith
  have hq0 : (b * p.L + n) * p.R ≤ EK p := le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) hq1
  have hb0 : b * p.L * p.R ≤ EK p := le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) hq0
  set Q := blkQ k p a' b (((bst' p a' b n).1 + (bst' p a' b n).2) / 2) with hQ
  have hact : ∀ r < p.R,
      aliceAct (kCutGame k) (algK P k vA) SB T ((b * p.L + n) * p.R + r) = Q := by
    intro r hr
    have hlt : (b * p.L + n) * p.R + r < EK p := by
      have : (b * p.L + n + 1) * p.R = (b * p.L + n) * p.R + p.R := by ring
      omega
    rw [algK_act, if_pos hlt, explK_eq k p ans b n r hn hr]
    have h1 : bst' p ans b n = bst' p a' b n :=
      (bst'_congr p a' ans b n (fun i hi => hag i (lt_of_lt_of_le hi hq0))).symm
    rw [h1, hQ]
    exact (blkQ_congr k p a' ans b _ (fun i hi => hag i (lt_of_lt_of_le hi hb0))).symm
  have hstep := step_gen vB (algK P k vA) SB T (b * p.L + n) p.R hR (hq1.trans hE) Q hact
    (blkS p a' b).1
  have hm : majK p.R a' (blkS p a' b).1 (b * p.L + n) = majK p.R ans (blkS p a' b).1 (b * p.L + n) :=
    majK_congr _ _ _ _ _ (fun i hi => hag i (lt_of_lt_of_le hi hq1))
  rw [hm]
  exact hstep

/-- Outcome of a block, given the value formula for its queries. -/
lemma block_out {vB : ℝ → ℝ} (hvB : IsDensity δ Δ vB) (P : ℕ → PK) (k : ℕ) (vA : ℝ → ℝ)
    (SB : BobStrategy (kCutGame k)) (T : ℕ) (hR : 1 ≤ (P T).R) (hE : EK (P T) ≤ T) (b : ℕ)
    (hb : b < (P T).Nm + 2) (pb : Fin 2) (s e θ : ℝ)
    (hS : blkS (P T) (ansK P k vA SB T) b = (pb, s, e)) (hs : s ∈ Icc (0 : ℝ) 1) (hse : s ≤ e)
    (he : e ≤ 1) (hθ : 0 ≤ θ + regB (kCutGame k) vB (algK P k vA) SB T / (P T).R)
    (hD : ∀ z ∈ Icc s e,
      pieceValue vB (altPiece (blkQ k (P T) (ansK P k vA SB T) b z).1 pb) -
        pieceValue vB (altPiece (blkQ k (P T) (ansK P k vA SB T) b z).1 pb.rev) =
        2 * (ival vB s z - θ)) :
    s ≤ (bst' (P T) (ansK P k vA SB T) b (P T).L).2 ∧
      (bst' (P T) (ansK P k vA SB T) b (P T).L).2 ≤ e ∧
      ival vB s (bst' (P T) (ansK P k vA SB T) b (P T).L).2 ≤
        θ + regB (kCutGame k) vB (algK P k vA) SB T / (P T).R + Δ / 2 ^ (P T).L ∧
      ((bst' (P T) (ansK P k vA SB T) b (P T).L).2 = e ∨
        θ - regB (kCutGame k) vB (algK P k vA) SB T / (P T).R ≤
          ival vB s (bst' (P T) (ansK P k vA SB T) b (P T).L).2) := by
  set a' := ansK P k vA SB T with ha'
  set p := P T with hp
  set τ := regB (kCutGame k) vB (algK P k vA) SB T / p.R with hτ
  have hbs : ∀ n, bst' p a' b n = bsrch p.R a' pb (b * p.L) s e n := by
    intro n; unfold bst'; rw [hS]
  have hinv := bsrch_inv vB p.R a' pb (b * p.L) p.L hse hθ (fun n hn => by
    have hst := step_K P k vA vB SB T hR hE b n hb hn
    rw [hS] at hst
    simp only at hst
    rw [hbs n] at hst
    obtain ⟨h1, h2, h3, _⟩ := bsrch_arith p.R a' pb (b * p.L) hse n
    have hmid : ((bsrch p.R a' pb (b * p.L) s e n).1 + (bsrch p.R a' pb (b * p.L) s e n).2) / 2 ∈
        Icc s e := ⟨by linarith, by linarith⟩
    rw [hD _ hmid] at hst
    constructor
    · intro h; have := hst.1 h; linarith
    · intro h; have := hst.2 h; linarith) p.L le_rfl
  rw [hbs]
  exact kinv_out hvB hs he hinv

end Aux

end DuelingMultiPieces

namespace DuelingMultiPieces

open MeasureTheory Set

namespace Aux

variable {δ Δ : ℝ}

/-- Bob's normalized regret `τ = Reg_B / R`. -/
noncomputable def tauK (P : ℕ → PK) (k : ℕ) (vA vB : ℝ → ℝ) (SB : BobStrategy (kCutGame k))
    (T : ℕ) : ℝ :=
  regB (kCutGame k) vB (algK P k vA) SB T / (P T).R

lemma rev0 : (0 : Fin 2).rev = 1 := rfl
lemma rev1 : (1 : Fin 2).rev = 0 := rfl

lemma ival_tele {v : ℝ → ℝ} (hv : IsDensity δ Δ v) (g : ℕ → ℝ) (hg : ∀ i, g i ∈ Icc (0 : ℝ) 1) :
    ∀ n, ∑ j ∈ Finset.range n, ival v (g j) (g (j + 1)) = ival v (g 0) (g n) := by
  intro n
  induction n with
  | zero => simp [ival_self]
  | succ n ih => rw [Finset.sum_range_succ, ih, ival_add hv (hg 0) (hg n) (hg (n + 1))]

section Good

variable {vB : ℝ → ℝ} (hvB : IsDensity δ Δ vB) (hδ : 0 < δ) (P : ℕ → PK) (k : ℕ) (hk : 3 ≤ k)
  (vA : ℝ → ℝ) (SB : BobStrategy (kCutGame k)) (T : ℕ) (hR : 1 ≤ (P T).R) (hE : EK (P T) ≤ T)
  (ν : ℝ) (hν : 0 < ν) (hη : 0 < (P T).η) (h8 : 8 * ν ≤ δ * (P T).η)
  (h6 : 6 * (Δ * (P T).η) ≤ 1) (hτ : tauK P k vA vB SB T ≤ ν / 2) (hLν : Δ / 2 ^ (P T).L ≤ ν / 2)

include hvB hδ hk hR hE hν hη h8 h6 hτ hLν

lemma tau_nonneg : 0 ≤ tauK P k vA vB SB T :=
  div_nonneg (regB_nonneg _ _ _ _) (by
    have h1 : (1 : ℝ) ≤ (P T).R := (by exact_mod_cast hR)
    linarith)

lemma med_good :
    1 / 2 - tauK P k vA vB SB T ≤ ival vB 0 (med (P T) (ansK P k vA SB T)) ∧
      ival vB 0 (med (P T) (ansK P k vA SB T)) ≤ 1 / 2 + ν ∧
      (P T).η < med (P T) (ansK P k vA SB T) := by
  have hτ0 := tau_nonneg hvB hδ P k hk vA SB T hR hE ν hν hη h8 h6 hτ hLν
  have hΔ1 := dens_one_le_Delta hvB
  have hδΔ : δ ≤ Δ := by
    have := hvB.2.1 0 ⟨le_rfl, zero_le_one⟩; linarith
  have hδη : δ * (P T).η ≤ Δ * (P T).η := mul_le_mul_of_nonneg_right hδΔ hη.le
  have hb := block_out hvB P k vA SB T hR hE 0 (by omega) 0 0 1 (1 / 2) (blkS_zero _ _)
    ⟨le_rfl, zero_le_one⟩ zero_le_one le_rfl (by unfold tauK at hτ0; linarith) (fun z hz => by
      rw [blkQ_zero, rev0]
      obtain ⟨e0, e1⟩ := pv_mk3 hvB k hk hz.1 hz.2 le_rfl le_rfl
      rw [e0, e1, ival_self]; ring)
  rw [← med_eq] at hb
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hb
  set m := med (P T) (ansK P k vA SB T) with hm
  have hup : ival vB 0 m ≤ 1 / 2 + ν := by unfold tauK at hτ; linarith
  have hlo : 1 / 2 - tauK P k vA vB SB T ≤ ival vB 0 m := by
    rcases hb4 with h | h
    · exfalso
      rw [h, ival_total hvB] at hup
      linarith
    · exact h
  refine ⟨hlo, hup, ?_⟩
  have hu := ival_upper hvB ⟨le_rfl, zero_le_one⟩ ⟨hb1, hb2⟩ hb1
  have : Δ * (P T).η < Δ * m := by nlinarith
  exact lt_of_mul_lt_mul_left this (by linarith)

lemma xz_good : xz (P T) (ansK P k vA SB T) = med (P T) (ansK P k vA SB T) - (P T).η := by
  have := (med_good hvB hδ P k hk vA SB T hR hE ν hν hη h8 h6 hτ hLν).2.2
  unfold xz; exact max_eq_left (by linarith)

/-- `θ₁ = 1/2 - F(x₀)`. -/
lemma theta_good :
    δ * (P T).η - ν ≤ 1 / 2 - ival vB 0 (xz (P T) (ansK P k vA SB T)) ∧
      1 / 2 - ival vB 0 (xz (P T) (ansK P k vA SB T)) ≤ Δ * (P T).η + ν / 2 := by
  obtain ⟨hlo, hup, hηm⟩ := med_good hvB hδ P k hk vA SB T hR hE ν hν hη h8 h6 hτ hLν
  have hx := xz_good hvB hδ P k hk vA SB T hR hE ν hν hη h8 h6 hτ hLν
  set m := med (P T) (ansK P k vA SB T)
  have hm := med_mem (P T) (ansK P k vA SB T)
  have hxm : m - (P T).η ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hm.2]⟩
  rw [hx]
  have hadd := ival_add hvB (a := 0) ⟨le_rfl, zero_le_one⟩ hxm hm
  have hl := ival_lower hvB hxm hm (by linarith)
  have hu := ival_upper hvB hxm hm (by linarith)
  rw [show m - (m - (P T).η) = (P T).η by ring] at hl hu
  constructor <;> linarith

lemma xt_good :
    1 / 2 - ival vB 0 (xz (P T) (ansK P k vA SB T)) - tauK P k vA vB SB T ≤
        ival vB (med (P T) (ansK P k vA SB T)) (xt (P T) (ansK P k vA SB T)) ∧
      ival vB (med (P T) (ansK P k vA SB T)) (xt (P T) (ansK P k vA SB T)) ≤
        1 / 2 - ival vB 0 (xz (P T) (ansK P k vA SB T)) + ν := by
  have hτ0 := tau_nonneg hvB hδ P k hk vA SB T hR hE ν hν hη h8 h6 hτ hLν
  obtain ⟨hlo, hup, hηm⟩ := med_good hvB hδ P k hk vA SB T hR hE ν hν hη h8 h6 hτ hLν
  obtain ⟨ht1, ht2⟩ := theta_good hvB hδ P k hk vA SB T hR hE ν hν hη h8 h6 hτ hLν
  have hΔ1 := dens_one_le_Delta hvB
  have hδΔ : δ ≤ Δ := by
    have := hvB.2.1 0 ⟨le_rfl, zero_le_one⟩; linarith
  have hδη : δ * (P T).η ≤ Δ * (P T).η := mul_le_mul_of_nonneg_right hδΔ hη.le
  set a' := ansK P k vA SB T
  have hm := med_mem (P T) a'
  have hz := xz_mem (P T) a' hη.le
  set θ := 1 / 2 - ival vB 0 (xz (P T) a') with hθ
  have hb := block_out hvB P k vA SB T hR hE 1 (by omega) 0 (med (P T) a') 1 θ (blkS_one _ _)
    hm hm.2 le_rfl (by unfold tauK at hτ0; linarith) (fun z hz' => by
      rw [blkQ_one, rev0]
      obtain ⟨e0, e1⟩ := pv_mk3 hvB k hk hz.1 hz.2 hz'.1 hz'.2
      rw [e0, e1, hθ]; ring)
  rw [← xt_eq] at hb
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hb
  have hup' : ival vB (med (P T) a') (xt (P T) a') ≤ θ + ν := by unfold tauK at hτ; linarith
  refine ⟨?_, hup'⟩
  rcases hb4 with h | h
  · exfalso
    rw [h] at hup'
    have := ival_add hvB (a := 0) ⟨le_rfl, zero_le_one⟩ hm ⟨zero_le_one, le_rfl⟩
    rw [ival_total hvB] at this
    linarith
  · unfold tauK; exact h

/-- One chain step. -/
lemma step_good (j : ℕ) (hj : j < (P T).Nm) :
    ival vB (pt (P T) (ansK P k vA SB T) j) (pt (P T) (ansK P k vA SB T) (j + 1)) ≤
        1 / 2 - ival vB 0 (xz (P T) (ansK P k vA SB T)) + 3 * ν ∧
      (pt (P T) (ansK P k vA SB T) (j + 1) = 1 ∨
        (pt (P T) (ansK P k vA SB T) j < xz (P T) (ansK P k vA SB T) ∧
          pt (P T) (ansK P k vA SB T) (j + 1) = xz (P T) (ansK P k vA SB T)) ∨
        1 / 2 - ival vB 0 (xz (P T) (ansK P k vA SB T)) - 3 * ν ≤
          ival vB (pt (P T) (ansK P k vA SB T) j) (pt (P T) (ansK P k vA SB T) (j + 1))) := by
  have hτ0 := tau_nonneg hvB hδ P k hk vA SB T hR hE ν hν hη h8 h6 hτ hLν
  obtain ⟨hlo, hup, hηm⟩ := med_good hvB hδ P k hk vA SB T hR hE ν hν hη h8 h6 hτ hLν
  obtain ⟨ht1, ht2⟩ := theta_good hvB hδ P k hk vA SB T hR hE ν hν hη h8 h6 hτ hLν
  obtain ⟨hx1, hx2⟩ := xt_good hvB hδ P k hk vA SB T hR hE ν hν hη h8 h6 hτ hLν
  simp only [tauK] at hτ hτ0 hlo hx1
  set a' := ansK P k vA SB T
  have hm := med_mem (P T) a'
  have hz := xz_mem (P T) a' hη.le
  have ht := xt_mem (P T) a'
  have hpj := (pt_arith (P T) a' hη.le j).1
  set θ := 1 / 2 - ival vB 0 (xz (P T) a') with hθ
  have hFt := ival_add hvB (a := 0) ⟨le_rfl, zero_le_one⟩ hm ⟨hm.1.trans ht.1, ht.2⟩
  rw [pt_eq]
  by_cases hc : pt (P T) a' j < xz (P T) a'
  · -- left mode
    set θ2 := ival vB 0 (xt (P T) a') - 1 / 2 with hθ2
    have hS : blkS (P T) a' (j + 2) = (1, pt (P T) a' j, xz (P T) a') := by rw [blkS_two, if_pos hc]
    have hb := block_out hvB P k vA SB T hR hE (j + 2) (by omega) 1 (pt (P T) a' j) (xz (P T) a') θ2
      hS hpj hc.le (hz.2.trans hm.2) (by linarith) (fun z hz' => by
        rw [blkQ_two, if_pos hc, rev1]
        have hzt : z ≤ xt (P T) a' := hz'.2.trans (hz.2.trans ht.1)
        obtain ⟨e0, e1⟩ := pv_mk3 hvB k hk hpj.1 hz'.1 hzt ht.2
        have hzI : z ∈ Icc (0 : ℝ) 1 := ⟨hpj.1.trans hz'.1, hzt.trans ht.2⟩
        have a1 := ival_add hvB (a := 0) ⟨le_rfl, zero_le_one⟩ hpj hzI
        have a2 := ival_add hvB (a := 0) ⟨le_rfl, zero_le_one⟩ hzI ⟨hm.1.trans ht.1, ht.2⟩
        rw [e0, e1, hθ2]; linarith)
    rw [← pt_eq] at hb ⊢
    obtain ⟨_, _, hb3, hb4⟩ := hb
    refine ⟨by linarith, ?_⟩
    rcases hb4 with h | h
    · exact Or.inr (Or.inl ⟨hc, h⟩)
    · exact Or.inr (Or.inr (by linarith))
  · -- right mode
    push Not at hc
    have hS : blkS (P T) a' (j + 2) = (0, pt (P T) a' j, 1) := by
      rw [blkS_two, if_neg (not_lt.2 hc)]
    have hb := block_out hvB P k vA SB T hR hE (j + 2) (by omega) 0 (pt (P T) a' j) 1 θ
      hS hpj hpj.2 le_rfl (by linarith) (fun z hz' => by
        rw [blkQ_two, if_neg (not_lt.2 hc), rev0]
        obtain ⟨e0, e1⟩ := pv_mk3 hvB k hk hz.1 hc hz'.1 hz'.2
        rw [e0, e1, hθ]; ring)
    rw [← pt_eq] at hb ⊢
    obtain ⟨_, _, hb3, hb4⟩ := hb
    refine ⟨by linarith, ?_⟩
    rcases hb4 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (by linarith))

/-- **The grid produced by a good run.** -/
theorem chain_good (hNm : 4 ≤ (P T).Nm * (δ * (P T).η)) :
    ∃ θ : ℝ, δ * (P T).η / 2 ≤ θ - 3 * ν ∧ θ + 3 * ν ≤ 2 * (Δ * (P T).η) ∧
      GridOK (gN (P T) (ansK P k vA SB T)) (pt (P T) (ansK P k vA SB T)) ∧
      gN (P T) (ansK P k vA SB T) + 1 ≤ (P T).Nm ∧ 2 ≤ gN (P T) (ansK P k vA SB T) ∧
      (∀ j ≤ gN (P T) (ansK P k vA SB T),
        ival vB (pt (P T) (ansK P k vA SB T) j) (pt (P T) (ansK P k vA SB T) (j + 1)) ≤ θ + 3 * ν) ∧
      ∃ X : Finset ℕ, X.card ≤ 2 ∧ ∀ j ≤ gN (P T) (ansK P k vA SB T), j ∉ X →
        θ - 3 * ν ≤ ival vB (pt (P T) (ansK P k vA SB T) j) (pt (P T) (ansK P k vA SB T) (j + 1)) := by
  obtain ⟨ht1, ht2⟩ := theta_good hvB hδ P k hk vA SB T hR hE ν hν hη h8 h6 hτ hLν
  have hstep := step_good hvB hδ P k hk vA SB T hR hE ν hν hη h8 h6 hτ hLν
  have hΔ1 := dens_one_le_Delta hvB
  have hδΔ : δ ≤ Δ := by
    have := hvB.2.1 0 ⟨le_rfl, zero_le_one⟩; linarith
  have hδη : δ * (P T).η ≤ Δ * (P T).η := mul_le_mul_of_nonneg_right hδΔ hη.le
  set a' := ansK P k vA SB T
  set p := P T with hp
  set θ := 1 / 2 - ival vB 0 (xz p a') with hθ
  set g := pt p a' with hg
  have hmono := pt_mono p a' hη.le
  have hmem : ∀ i, g i ∈ Icc (0 : ℝ) 1 := fun i => (pt_arith p a' hη.le i).1
  have hθm : δ * p.η / 2 ≤ θ - 3 * ν := by linarith
  have hθp : θ + 3 * ν ≤ 2 * (Δ * p.η) := by linarith
  have hθm0 : 0 < θ - 3 * ν := by nlinarith
  have hθp4 : θ + 3 * ν ≤ 1 / 3 := by linarith
  have hFmono : ∀ i, ival vB 0 (g i) ≤ ival vB 0 (g (i + 1)) := by
    intro i
    have := ival_add hvB (a := 0) ⟨le_rfl, zero_le_one⟩ (hmem i) (hmem (i + 1))
    have := ival_nonneg hvB hδ (hmem i) (hmem (i + 1)) (hmono (Nat.le_succ i))
    linarith
  -- potential
  have hpot : ∀ j ≤ p.Nm, g j < 1 →
      (j : ℝ) * (θ - 3 * ν) ≤ ival vB 0 (g j) + (if xz p a' ≤ g j then θ - 3 * ν else 0) := by
    intro j
    induction j with
    | zero =>
      intro _ _
      simp only [Nat.cast_zero, zero_mul]
      have : g 0 = 0 := rfl
      rw [this, ival_self]
      split_ifs <;> linarith
    | succ j ih =>
      intro hj hlt
      have hlt' : g j < 1 := lt_of_le_of_lt (hmono (Nat.le_succ j)) hlt
      have hih := ih (by omega) hlt'
      have hadd := ival_add hvB (a := 0) ⟨le_rfl, zero_le_one⟩ (hmem j) (hmem (j + 1))
      have hFm := hFmono j
      obtain ⟨_, hc⟩ := hstep j (by omega)
      push_cast
      rcases hc with h | ⟨h1, h2⟩ | h
      · exact absurd h (ne_of_lt hlt)
      · rw [if_neg (not_le.2 h1)] at hih
        rw [if_pos (le_of_eq h2.symm)]
        linarith
      · have : (if xz p a' ≤ g j then θ - 3 * ν else 0) ≤
            (if xz p a' ≤ g (j + 1) then θ - 3 * ν else 0) := by
          split_ifs with h1 h2
          · exact le_rfl
          · exact absurd (h1.trans (hmono (Nat.le_succ j))) h2
          · linarith
          · exact le_rfl
        linarith
  have hNm1 : g p.Nm = 1 := by
    by_contra hne
    have hlt : g p.Nm < 1 := lt_of_le_of_ne (hmem _).2 hne
    have := hpot p.Nm le_rfl hlt
    have hF1 : ival vB 0 (g p.Nm) ≤ 1 := by
      have := ival_add hvB (a := 0) ⟨le_rfl, zero_le_one⟩ (hmem p.Nm) ⟨zero_le_one, le_rfl⟩
      rw [ival_total hvB] at this
      have := ival_nonneg hvB hδ (hmem p.Nm) ⟨zero_le_one, le_rfl⟩ (hmem p.Nm).2
      linarith
    have hif : (if xz p a' ≤ g p.Nm then θ - 3 * ν else 0) ≤ θ - 3 * ν := by
      split_ifs <;> linarith
    have : (p.Nm : ℝ) * (δ * p.η) / 2 ≤ (p.Nm : ℝ) * (θ - 3 * ν) := by
      have h0 : (0 : ℝ) ≤ p.Nm := Nat.cast_nonneg _
      nlinarith
    linarith
  -- the grid size
  have hN0 : g (gN p a') < 1 := by
    classical
    unfold gN
    exact Nat.findGreatest_spec (P := fun j => pt p a' j < 1) (m := 0) (Nat.zero_le _)
      (by show (0 : ℝ) < 1; norm_num)
  have hNle : gN p a' ≤ p.Nm := by unfold gN; exact Nat.findGreatest_le _
  have hNlt : gN p a' < p.Nm := by
    rcases lt_or_eq_of_le hNle with h | h
    · exact h
    · rw [h, hNm1] at hN0; exact absurd hN0 (lt_irrefl 1)
  have hN1 : g (gN p a' + 1) = 1 := by
    classical
    have := Nat.findGreatest_is_greatest (P := fun j => pt p a' j < 1) (n := p.Nm)
      (k := gN p a' + 1) (by unfold gN; omega) (by omega)
    exact le_antisymm (hmem _).2 (not_lt.1 this)
  set N := gN p a' with hN
  have hlt1 : ∀ j ≤ N, g j < 1 := fun j hj => lt_of_le_of_lt (hmono hj) hN0
  have hstrict : ∀ j ≤ N, g j < g (j + 1) := by
    intro j hj
    obtain ⟨_, hc⟩ := hstep j (by omega)
    rcases hc with h | ⟨h1, h2⟩ | h
    · rw [h]; exact hlt1 j hj
    · rw [h2]; exact h1
    · rcases lt_or_eq_of_le (hmono (Nat.le_succ j)) with h' | h'
      · exact h'
      · exfalso
        have e : g (j + 1) = g j := h'.symm
        rw [e, ival_self] at h
        linarith
  have hinj : ∀ i i', i ≤ N + 1 → i' ≤ N + 1 → g i = g i' → i = i' := by
    have hlt : ∀ i i', i < i' → i' ≤ N + 1 → g i < g i' := fun i i' h h' =>
      lt_of_lt_of_le (hstrict i (by omega)) (hmono (by omega))
    intro i i' hi hi' he
    rcases lt_trichotomy i i' with h | h | h
    · exact absurd he (ne_of_lt (hlt i i' h hi'))
    · exact h
    · exact absurd he.symm (ne_of_lt (hlt i' i h hi))
  refine ⟨θ, hθm, hθp, ⟨hmono, rfl, hN1, fun i => (hmem i).2⟩, by omega, ?_, ?_, ?_⟩
  · -- N ≥ 2
    have htele := ival_tele hvB g hmem (N + 1)
    rw [show g 0 = 0 from rfl, hN1, ival_total hvB] at htele
    have hle : ∑ j ∈ Finset.range (N + 1), ival vB (g j) (g (j + 1)) ≤ (N + 1 : ℕ) * (1 / 3 : ℝ) := by
      calc ∑ j ∈ Finset.range (N + 1), ival vB (g j) (g (j + 1))
          ≤ ∑ j ∈ Finset.range (N + 1), (1 / 3 : ℝ) := by
            apply Finset.sum_le_sum
            intro j hj
            have := (hstep j (by have := Finset.mem_range.1 hj; omega)).1
            linarith
        _ = (N + 1 : ℕ) * (1 / 3 : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [htele] at hle
    have : (3 : ℝ) ≤ (N + 1 : ℕ) := by linarith
    have : 3 ≤ N + 1 := by exact_mod_cast this
    omega
  · intro j hj
    exact (hstep j (by omega)).1
  · refine ⟨(Finset.range (N + 1)).filter (fun j => g (j + 1) = xz p a' ∨ g (j + 1) = 1), ?_, ?_⟩
    · have hsub : (Finset.range (N + 1)).filter (fun j => g (j + 1) = xz p a' ∨ g (j + 1) = 1) ⊆
          (Finset.range (N + 1)).filter (fun j => g (j + 1) = xz p a') ∪
            (Finset.range (N + 1)).filter (fun j => g (j + 1) = 1) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_union] at hj ⊢
        rcases hj.2 with h | h
        · exact Or.inl ⟨hj.1, h⟩
        · exact Or.inr ⟨hj.1, h⟩
      have hc : ∀ c : ℝ, ((Finset.range (N + 1)).filter (fun j => g (j + 1) = c)).card ≤ 1 := by
        intro c
        apply Finset.card_le_one.2
        intro a ha b hb
        simp only [Finset.mem_filter, Finset.mem_range] at ha hb
        have := hinj (a + 1) (b + 1) (by omega) (by omega) (ha.2.trans hb.2.symm)
        omega
      calc _ ≤ _ := Finset.card_le_card hsub
        _ ≤ _ := Finset.card_union_le _ _
        _ ≤ 1 + 1 := add_le_add (hc _) (hc _)
    · intro j hj hjX
      simp only [Finset.mem_filter, Finset.mem_range, not_and, not_or] at hjX
      obtain ⟨hn1, hn2⟩ := hjX (by omega)
      obtain ⟨_, hc⟩ := hstep j (by omega)
      rcases hc with h | ⟨_, h2⟩ | h
      · exact absurd h hn2
      · exact absurd h2 hn1
      · exact h

end Good

end Aux

end DuelingMultiPieces

namespace DuelingMultiPieces

open MeasureTheory Set

namespace Aux

variable {δ Δ : ℝ}

/-- **Regret of the k-cut algorithm.** -/
theorem algK_regret {vA vB : ℝ → ℝ} (hvA : IsDensity δ Δ vA) (hvB : IsDensity δ Δ vB)
    (hδ : 0 < δ) (P : ℕ → PK) (k : ℕ) (hk : 3 ≤ k) (SB : BobStrategy (kCutGame k)) (T : ℕ)
    (hR : 1 ≤ (P T).R) (hE : EK (P T) ≤ T) (ν : ℝ) (hν : 0 < ν) (hη : 0 < (P T).η)
    (h8 : 8 * ν ≤ δ * (P T).η) (h6 : 6 * (Δ * (P T).η) ≤ 1)
    (hτ : tauK P k vA vB SB T ≤ ν / 2) (hLν : Δ / 2 ^ (P T).L ≤ ν / 2)
    (hNm : 4 ≤ (P T).Nm * (δ * (P T).η))
    (hH1 : 24 * ν ≤ (δ * (P T).η) ^ 2)
    (hH3 : 24 * (P T).Nm * ν ≤ δ * (P T).η) :
    regA (kCutGame k) vA vB (algK P k vA) SB T ≤
      (EK (P T) : ℝ) + T * ((5 * k + 8) * (Δ * (2 * (Δ * (P T).η)) / δ)) +
        regB (kCutGame k) vB (algK P k vA) SB T / (δ * (P T).η / 4) := by
  obtain ⟨θ, hθm, hθp, hg, hNlt, hN2, hcB, X, hX, hlow⟩ :=
    chain_good hvB hδ P k hk vA SB T hR hE ν hν hη h8 h6 hτ hLν hNm
  set p := P T with hp
  set a' := ansK P k vA SB T with ha'
  set N := gN p a' with hN
  set g := pt p a' with hg'
  set B := regB (kCutGame k) vB (algK P k vA) SB T with hB
  have hB0 : 0 ≤ B := regB_nonneg _ _ _ _
  have hθm0 : 0 < θ - 3 * ν := by nlinarith
  have hcA : ∀ j ≤ N, ival vA (g j) (g (j + 1)) ≤ Δ * (θ + 3 * ν) / δ := by
    intro j hj
    have hm := gridOK_mem hg j
    have hm1 := gridOK_mem hg (j + 1)
    have hle := hg.1 (Nat.le_succ j)
    have hu := ival_upper hvA hm hm1 hle
    have hl := ival_lower hvB hm hm1 hle
    have hc := hcB j hj
    have hΔ : 0 ≤ Δ := by linarith [dens_one_le_Delta hvA]
    rw [le_div_iff₀ hδ]
    nlinarith
  have H1 : (θ + 3 * ν) - (θ - 3 * ν) ≤ (θ - 3 * ν) * (θ + 3 * ν) := by nlinarith
  have H2 : (θ + 3 * ν) - (θ - 3 * ν) ≤ θ - 3 * ν := by
    have hδΔ : δ ≤ Δ := by
      have := hvB.2.1 0 ⟨le_rfl, zero_le_one⟩; linarith
    have : δ * (P T).η ≤ 1 / 6 := by nlinarith
    nlinarith
  -- every Stackelberg-feasible cut is matched by a candidate
  have hexist : ∀ (y : CutVec k) (a : Fin 2),
      pieceValue vB (altPiece y.1 a) ≤ pieceValue vB (altPiece y.1 a.rev) →
      ∃ c : (Fin k → Fin (p.Nm + 1)) × Fin 2,
        pieceValue vA (altPiece y.1 a) - (5 * k + 8) * (Δ * (θ + 3 * ν) / δ) ≤ candK k p vA a' c := by
    intro y a hy
    obtain ⟨J, hJ, hf, hv⟩ := grid_exist hvA hvB hδ (by omega) hg hN2 (θ - 3 * ν) (θ + 3 * ν)
      (Δ * (θ + 3 * ν) / δ) hθm0 (by linarith) hcB X hX hlow hcA H1 H2 y a hy
    let Jf : Fin k → Fin (p.Nm + 1) := fun m => ⟨J m, by have := hJ.2 m; omega⟩
    refine ⟨(Jf, a), ?_⟩
    have : candK k p vA a' (Jf, a) = pieceValue vA (altPiece (gcut k g J).1 a) := by
      unfold candK
      rw [if_pos ⟨hJ, hf⟩]
    rw [this]; exact hv
  -- the best candidate is feasible
  set c := bestK k p vA a' with hc
  have hcfeas : FeasK N (fun m => (c.1 m : ℕ)) c.2 := by
    have hJ0 : JOK N (fun _ : Fin k => 0) := ⟨fun _ _ _ => le_rfl, fun _ => Nat.zero_le _⟩
    obtain ⟨J, hJ, _, hcard⟩ := move_iter (by omega) N ((0 : Fin 2) : ℕ)
      (cellsOf N (fun _ : Fin k => 0) ((0 : Fin 2) : ℕ)).card _ hJ0 le_rfl
    have hc0 : (cellsOf N J ((0 : Fin 2) : ℕ)).card = 0 := by omega
    have htot := card_add_rev J hJ 0
    let Jf : Fin k → Fin (p.Nm + 1) := fun m => ⟨J m, by have := hJ.2 m; omega⟩
    have hF : FeasK N J 0 := ⟨hJ, by omega⟩
    have hval : candK k p vA a' (Jf, 0) = pieceValue vA (altPiece (gcut k g J).1 0) := by
      unfold candK
      rw [if_pos (hF : FeasK N (fun m => ((Jf, (0 : Fin 2)).1 m : ℕ)) (Jf, (0 : Fin 2)).2)]
    have hb := bestK_spec k p vA a' (Jf, 0)
    have hpos : 0 ≤ pieceValue vA (altPiece (gcut k g J).1 0) := pv_nonneg_dens hvA hδ _ _
    by_contra hno
    have : candK k p vA a' c = -1 := by unfold candK; rw [if_neg hno]
    linarith
  have hcval : candK k p vA a' c = pieceValue vA (altPiece (gcut k g (fun m => (c.1 m : ℕ))).1 c.2) := by
    unfold candK; rw [if_pos hcfeas]
  -- the Stackelberg value is approximated
  set loss := (5 * k + 8) * (Δ * (θ + 3 * ν) / δ) with hloss
  have hstack : stackValue (kCutGame k) vA vB ≤ candK k p vA a' c + loss := by
    apply stack_le_of
    intro y a hy
    obtain ⟨c0, hc0⟩ := hexist y a hy
    have := bestK_spec k p vA a' c0
    linarith
  have hloss_le : loss ≤ (5 * k + 8) * (Δ * (2 * (Δ * p.η)) / δ) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply div_le_div_of_nonneg_right _ hδ.le
    apply mul_le_mul_of_nonneg_left hθp (by linarith [dens_one_le_Delta hvA])
  -- margin of the committed cut
  set xs := gcut k g (fun m => (c.1 m : ℕ)) with hxs
  have hmarg := grid_margin hvB hδ hg (θ - 3 * ν) (θ + 3 * ν) hθm0.le (by linarith) hcB X hX hlow
    (fun m => (c.1 m : ℕ)) hcfeas.1 c.2 hcfeas.2
  have hμ : δ * p.η / 4 ≤ (θ - 3 * ν) - (N + 1) * ((θ + 3 * ν) - (θ - 3 * ν)) := by
    have : ((N : ℝ) + 1) ≤ p.Nm := by exact_mod_cast hNlt
    nlinarith
  have hμ0 : 0 < δ * p.η / 4 := by positivity
  have hstack1 := stack_le_one vB hvA hδ k
  -- per-round bound
  have hround : ∀ t ∈ Finset.range T,
      stackValue (kCutGame k) vA vB - aliceUtil (kCutGame k) vA (algK P k vA) SB T t ≤
        (if t < EK p then (1 : ℝ) else 0) + loss + termB vB (algK P k vA) SB T t / (δ * p.η / 4) := by
    intro t _
    have htb := div_nonneg (termB_nonneg vB (algK P k vA) SB T t) hμ0.le
    have hu0 : 0 ≤ aliceUtil (kCutGame k) vA (algK P k vA) SB T t := pv_nonneg_dens hvA hδ _ _
    have hl0 : 0 ≤ loss := by
      have := (cell_nonneg hvA hδ hg 0).trans (hcA 0 (Nat.zero_le _))
      positivity
    by_cases ht : t < EK p
    · rw [if_pos ht]; linarith
    · rw [if_neg ht]
      have hact : aliceAct (kCutGame k) (algK P k vA) SB T t = xs := by
        rw [algK_act, if_neg ht]; rfl
      by_cases hdev : bobBin (kCutGame k) (algK P k vA) SB T t = c.2
      · have hterm : δ * p.η / 4 ≤ termB vB (algK P k vA) SB T t := by
          unfold termB bobUtil
          rw [hdev, hact]
          change δ * p.η / 4 ≤ max (pieceValue vB (altPiece xs.1 0))
            (pieceValue vB (altPiece xs.1 1)) - pieceValue vB (altPiece xs.1 c.2)
          have : pieceValue vB (altPiece xs.1 c.2.rev) ≤
              max (pieceValue vB (altPiece xs.1 0)) (pieceValue vB (altPiece xs.1 1)) := by
            generalize c.2.rev = r
            fin_cases r
            · exact le_max_left _ _
            · exact le_max_right _ _
          linarith
        have : 1 ≤ termB vB (algK P k vA) SB T t / (δ * p.η / 4) := by
          rw [le_div_iff₀ hμ0]; linarith
        linarith
      · have hrev : (bobBin (kCutGame k) (algK P k vA) SB T t).rev = c.2 := by
          generalize bobBin (kCutGame k) (algK P k vA) SB T t = b at hdev
          generalize c.2 = d at hdev
          fin_cases b <;> fin_cases d <;> simp_all
        have hu : aliceUtil (kCutGame k) vA (algK P k vA) SB T t = candK k p vA a' c := by
          rw [hcval]
          unfold aliceUtil
          rw [hrev, hact]; rfl
        rw [hu]
        linarith
  unfold regA
  calc ∑ t ∈ Finset.range T, (stackValue (kCutGame k) vA vB - aliceUtil (kCutGame k) vA (algK P k vA) SB T t)
      ≤ ∑ t ∈ Finset.range T, ((if t < EK p then (1 : ℝ) else 0) + loss +
          termB vB (algK P k vA) SB T t / (δ * p.η / 4)) := Finset.sum_le_sum hround
    _ = (∑ t ∈ Finset.range T, (if t < EK p then (1 : ℝ) else 0)) + T * loss +
          (∑ t ∈ Finset.range T, termB vB (algK P k vA) SB T t) / (δ * p.η / 4) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          Finset.sum_div, nsmul_eq_mul]
    _ ≤ (EK p : ℝ) + T * ((5 * k + 8) * (Δ * (2 * (Δ * p.η)) / δ)) + B / (δ * p.η / 4) := by
        have h1 : (∑ t ∈ Finset.range T, (if t < EK p then (1 : ℝ) else 0)) = EK p := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            mul_one]
          have : (Finset.range T).filter (fun t => t < EK p) = Finset.range (EK p) := by
            ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [this, Finset.card_range]
        rw [h1, ← regB_eq]
        have : (T : ℝ) * loss ≤ T * ((5 * k + 8) * (Δ * (2 * (Δ * p.η)) / δ)) :=
          mul_le_mul_of_nonneg_left hloss_le (Nat.cast_nonneg _)
        linarith

end Aux

end DuelingMultiPieces

namespace DuelingMultiPieces

open MeasureTheory Set

namespace Aux

variable {δ Δ : ℝ}

/-- Parameters from the shift `η` and the repetition count `R`. -/
noncomputable def mkPK (δ Δ η : ℝ) (R : ℕ) : PK :=
  ⟨η, ⌈4 / (δ * η)⌉₊, Nat.log 2 ⌈240 * Δ / (δ * η) ^ 2⌉₊ + 1, R⟩

lemma regA_le_T {vA vB : ℝ → ℝ} (hvA : IsDensity δ Δ vA) (hδ : 0 < δ) (k : ℕ)
    (SA : AliceStrategy (kCutGame k)) (SB : BobStrategy (kCutGame k)) (T : ℕ) :
    regA (kCutGame k) vA vB SA SB T ≤ T := by
  unfold regA
  calc ∑ t ∈ Finset.range T, (stackValue (kCutGame k) vA vB - aliceUtil (kCutGame k) vA SA SB T t)
      ≤ ∑ t ∈ Finset.range T, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro t _
        have h1 := stack_le_one vB hvA hδ k
        have h2 : 0 ≤ aliceUtil (kCutGame k) vA SA SB T t := pv_nonneg_dens hvA hδ _ _
        linarith
    _ = T := by simp

lemma log_two_gt_half' : (1 : ℝ) / 2 < Real.log 2 := by
  have := Real.log_two_gt_d9; linarith

lemma natLog_le' (n : ℕ) (hn : 1 ≤ n) : (Nat.log 2 n : ℝ) ≤ 2 * Real.log n := by
  have h := Real.natLog_le_logb n 2
  have hl := log_two_gt_half'
  have hlogT : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  rw [Real.logb] at h
  push_cast at h
  calc (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := h
    _ ≤ 2 * Real.log n := by
      rw [div_le_iff₀ (by linarith)]; nlinarith

/-- **Bound for the parameter choice `mkPK`.** -/
theorem algK_bound {vA vB : ℝ → ℝ} (hvA : IsDensity δ Δ vA) (hvB : IsDensity δ Δ vB)
    (hδ : 0 < δ) (P : ℕ → PK) (k : ℕ) (hk : 3 ≤ k) (SB : BobStrategy (kCutGame k)) (T : ℕ)
    (η : ℝ) (R : ℕ) (hP : P T = mkPK δ Δ η R) (hR : 1 ≤ R) (hη : 0 < η) (h6 : 6 * (Δ * η) ≤ 1)
    (hτ : regB (kCutGame k) vB (algK P k vA) SB T / R ≤ (δ * η) ^ 2 / 240) :
    regA (kCutGame k) vA vB (algK P k vA) SB T ≤
      (4 / (δ * η) + 3) * (2 * Real.log (240 * Δ / (δ * η) ^ 2 + 1) + 1) * R +
        T * ((5 * k + 8) * (Δ * (2 * (Δ * η)) / δ)) +
        regB (kCutGame k) vB (algK P k vA) SB T / (δ * η / 4) := by
  have hΔ1 := dens_one_le_Delta hvA
  have hδΔ : δ ≤ Δ := by
    have := hvA.2.1 0 ⟨le_rfl, zero_le_one⟩; linarith
  have hδη : 0 < δ * η := mul_pos hδ hη
  have hδη6 : δ * η ≤ 1 / 6 := by nlinarith
  set x := δ * η with hx
  set X := 240 * Δ / x ^ 2 with hX
  have hX0 : 0 < X := by positivity
  set ν := x ^ 2 / 120 with hν
  have hν0 : 0 < ν := by positivity
  have hpη : (P T).η = η := by rw [hP]; rfl
  have hpR : (P T).R = R := by rw [hP]; rfl
  have hpNm : (P T).Nm = ⌈4 / x⌉₊ := by rw [hP]; rfl
  have hpL : (P T).L = Nat.log 2 ⌈X⌉₊ + 1 := by rw [hP]; rfl
  have hNm1 : 4 / x ≤ ((P T).Nm : ℝ) := by rw [hpNm]; exact Nat.le_ceil _
  have hNm2 : ((P T).Nm : ℝ) ≤ 4 / x + 1 := by
    rw [hpNm]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hceil1 : 1 ≤ ⌈X⌉₊ := Nat.one_le_iff_ne_zero.2 (by
    intro h; rw [Nat.ceil_eq_zero] at h; linarith)
  have h2L : X ≤ (2 : ℝ) ^ (P T).L := by
    rw [hpL]
    have h1 : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈X⌉₊ : ℝ) < (2 : ℝ) ^ (Nat.log 2 ⌈X⌉₊ + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) _
    linarith
  have hLbound : ((P T).L : ℝ) ≤ 2 * Real.log (X + 1) + 1 := by
    rw [hpL]; push_cast
    have h1 := natLog_le' ⌈X⌉₊ hceil1
    have h2 : Real.log (⌈X⌉₊ : ℝ) ≤ Real.log (X + 1) :=
      Real.log_le_log (by exact_mod_cast hceil1) (Nat.ceil_lt_add_one hX0.le).le
    linarith
  have hL0 : (0 : ℝ) ≤ 2 * Real.log (X + 1) + 1 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ X + 1 by linarith); linarith
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hEK : (EK (P T) : ℝ) ≤ (4 / x + 3) * (2 * Real.log (X + 1) + 1) * R := by
    unfold EK; push_cast
    rw [hpR]
    have : ((P T).Nm : ℝ) + 2 ≤ 4 / x + 3 := by linarith
    have hL00 : (0 : ℝ) ≤ (P T).L := Nat.cast_nonneg _
    have := mul_le_mul this hLbound hL00 (by positivity)
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hB0 : 0 ≤ regB (kCutGame k) vB (algK P k vA) SB T := regB_nonneg _ _ _ _
  have hrest : 0 ≤ (T : ℝ) * ((5 * k + 8) * (Δ * (2 * (Δ * η)) / δ)) +
      regB (kCutGame k) vB (algK P k vA) SB T / (x / 4) := by positivity
  have a8 : 8 * ν ≤ x := by rw [hν]; nlinarith
  have aL : Δ / 2 ^ (P T).L ≤ ν / 2 := by
    have hXe : X * (ν / 2) = Δ := by
      rw [hX, hν]; field_simp; ring
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right h2L (show 0 ≤ ν / 2 by positivity)
    linarith
  have aN : 4 ≤ ((P T).Nm : ℝ) * x := by
    have := mul_le_mul_of_nonneg_right hNm1 hδη.le
    rwa [div_mul_cancel₀ _ hδη.ne'] at this
  have aH1 : 24 * ν ≤ x ^ 2 := by rw [hν]; nlinarith
  have aH3 : 24 * ((P T).Nm : ℝ) * ν ≤ x := by
    have h1 : (24 : ℝ) * (P T).Nm * ν ≤ 24 * (4 / x + 1) * ν := by
      have := mul_le_mul_of_nonneg_right hNm2 hν0.le; nlinarith
    have e : 24 * (4 / x + 1) * ν = (96 * x + 24 * x ^ 2) / 120 := by
      rw [hν]; field_simp; ring
    nlinarith
  have aτ : tauK P k vA vB SB T ≤ ν / 2 := by
    unfold tauK; rw [hpR, hν]; linarith
  by_cases hE : EK (P T) ≤ T
  · have hreg := algK_regret hvA hvB hδ P k hk SB T (by rw [hpR]; exact hR) hE ν hν0
      (by rw [hpη]; exact hη) (by rw [hpη]; exact a8) (by rw [hpη]; exact h6) aτ aL
      (by rw [hpη]; exact aN) (by rw [hpη]; exact aH1) (by rw [hpη]; exact aH3)
    rw [hpη] at hreg
    linarith
  · push Not at hE
    have h1 := regA_le_T (vB := vB) hvA hδ k (algK P k vA) SB T
    have h2 : (T : ℝ) < EK (P T) := by exact_mod_cast hE
    linarith

end Aux

end DuelingMultiPieces

namespace DuelingMultiPieces

namespace Aux

open Filter Real

/-- Eventually `K · (log T)^p ≤ T^q` for `q > 0`. -/
lemma ev_logpow (K p q : ℝ) (hq : 0 < q) :
    ∀ᶠ T : ℕ in atTop, K * Real.log T ^ p ≤ (T : ℝ) ^ q := by
  have ho := (isLittleO_log_rpow_rpow_atTop p hq).bound (show (0 : ℝ) < 1 / (|K| + 1) by positivity)
  have h1 : ∀ᶠ x : ℝ in atTop, 1 ≤ x := eventually_ge_atTop 1
  have hx : ∀ᶠ x : ℝ in atTop, K * Real.log x ^ p ≤ x ^ q := by
    filter_upwards [ho, h1] with x hx hx1
    have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hlp : 0 ≤ Real.log x ^ p := Real.rpow_nonneg hlog p
    have hxq : 0 ≤ x ^ q := Real.rpow_nonneg (by linarith) q
    rw [Real.norm_of_nonneg hlp, Real.norm_of_nonneg hxq] at hx
    have hK : K * Real.log x ^ p ≤ |K| * Real.log x ^ p :=
      mul_le_mul_of_nonneg_right (le_abs_self K) hlp
    have : |K| * Real.log x ^ p ≤ |K| * (1 / (|K| + 1) * x ^ q) :=
      mul_le_mul_of_nonneg_left hx (abs_nonneg K)
    have : |K| * (1 / (|K| + 1) * x ^ q) ≤ x ^ q := by
      rw [← mul_assoc, mul_one_div]
      have : |K| / (|K| + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      nlinarith
    linarith
  exact tendsto_natCast_atTop_atTop.eventually hx

/-- Eventually `K ≤ log T`. -/
lemma ev_log_ge (K : ℝ) : ∀ᶠ T : ℕ in atTop, K ≤ Real.log T :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop K)

/-- Eventually `K ≤ (log T)^p` for `p > 0`. -/
lemma ev_logpow_ge (K p : ℝ) (hp : 0 < p) : ∀ᶠ T : ℕ in atTop, K ≤ Real.log T ^ p :=
  ((tendsto_rpow_atTop hp).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
    (eventually_ge_atTop K)

/-- Eventually `K ≤ T^q` for `q > 0`. -/
lemma ev_pow_ge (K q : ℝ) (hq : 0 < q) : ∀ᶠ T : ℕ in atTop, K ≤ (T : ℝ) ^ q :=
  ((tendsto_rpow_atTop hq).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop K)

end Aux

end DuelingMultiPieces

namespace DuelingMultiPieces

open MeasureTheory Set Filter

namespace Aux

lemma rpow_pow_nat {x : ℝ} (hx : 0 ≤ x) (y : ℝ) (n : ℕ) : (x ^ y) ^ n = x ^ (y * n) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]

lemma one_le_log_of_ge3 {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

/-- Parameters for Proposition 6. -/
noncomputable def P6 (δ Δ α : ℝ) (k : ℕ) (T : ℕ) : PK :=
  mkPK δ Δ (Real.log T ^ ((1 : ℝ) / 2) / ((T : ℝ) ^ ((1 - α) / 4) * (k : ℝ) ^ ((1 : ℝ) / 4)))
    (⌈(T : ℝ) ^ ((1 + α) / 2) * (k : ℝ) ^ ((1 : ℝ) / 2)⌉₊ + 1)

/-- The four terms of the exploration cost (Proposition 6). -/
lemma p6_t1 (a s r T δ M : ℝ) (ha : 0 < a) (hs : 1 ≤ s) (hr : 1 ≤ r) (hT : 0 < T) (hδ : 0 < δ)
    (hM : 0 ≤ M) (haT : a ^ 2 ≤ T) (hra : r ≤ a) :
    (4 / δ * (a * s / r) + 3) * (M * r ^ 2) * (T / a ^ 2 * s ^ 2 + 2) ≤
      M * (12 / δ + 9) * (T / a * s ^ 3 * r) := by
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := by linarith
  have hss3 : s ≤ s ^ 3 := by
    calc s = s * 1 := (mul_one s).symm
      _ ≤ s * s ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hs) hs0.le
      _ = s ^ 3 := by ring
  have hs3 : 1 ≤ s ^ 3 := one_le_pow₀ hs
  set Φ := T / a * s ^ 3 * r with hΦ
  have eΦ : Φ = T * s ^ 3 * r / a := by rw [hΦ]; ring
  have hX1 : a * s / r * r ^ 2 * (T / a ^ 2 * s ^ 2) = Φ := by rw [hΦ]; field_simp
  have hX2 : a * s / r * r ^ 2 * 2 ≤ 2 * Φ := by
    have e : a * s / r * r ^ 2 * 2 = 2 * (a * s * r) := by field_simp
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [eΦ, le_div_iff₀ ha]
    have h1 : a * s * r * a = a ^ 2 * (s * r) := by ring
    have h2 : a ^ 2 * (s * r) ≤ T * (s * r) := mul_le_mul_of_nonneg_right haT (by positivity)
    have h3 : T * (s * r) ≤ T * (s ^ 3 * r) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hss3 hr0.le) hT.le
    have h4 : T * (s ^ 3 * r) = T * s ^ 3 * r := by ring
    linarith
  have hX3 : r ^ 2 * (T / a ^ 2 * s ^ 2) ≤ Φ := by
    have e1 : r ^ 2 * (T / a ^ 2 * s ^ 2) = (T * s ^ 2 * r) * r / a ^ 2 := by ring
    have e2 : Φ = (T * s ^ 2 * r) * (s * a) / a ^ 2 := by rw [hΦ]; field_simp
    rw [e1, e2]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have : a ≤ s * a := le_mul_of_one_le_left ha.le hs
    linarith
  have hX4 : r ^ 2 ≤ Φ := by
    rw [eΦ, le_div_iff₀ ha]
    have h1 : r * a ≤ a * a := mul_le_mul_of_nonneg_right hra ha.le
    have h2 : a * a ≤ T * s ^ 3 := by
      have : T ≤ T * s ^ 3 := le_mul_of_one_le_right hT.le hs3
      nlinarith
    have h3 : r * (r * a) ≤ r * (T * s ^ 3) := mul_le_mul_of_nonneg_left (h1.trans h2) hr0.le
    have e : r ^ 2 * a = r * (r * a) := by ring
    have e' : r * (T * s ^ 3) = T * s ^ 3 * r := by ring
    linarith
  have e : (4 / δ * (a * s / r) + 3) * (M * r ^ 2) * (T / a ^ 2 * s ^ 2 + 2) =
      M * (4 / δ * (a * s / r * r ^ 2 * (T / a ^ 2 * s ^ 2)) + 4 / δ * (a * s / r * r ^ 2 * 2) +
        3 * (r ^ 2 * (T / a ^ 2 * s ^ 2)) + 6 * r ^ 2) := by ring
  rw [e, hX1]
  have hδ4 : 0 ≤ 4 / δ := by positivity
  have k1 := mul_le_mul_of_nonneg_left hX2 hδ4
  have k2 : 4 / δ * Φ + 4 / δ * (a * s / r * r ^ 2 * 2) + 3 * (r ^ 2 * (T / a ^ 2 * s ^ 2)) +
      6 * r ^ 2 ≤ (12 / δ + 9) * Φ := by
    have : 4 / δ * (2 * Φ) = 8 / δ * Φ := by ring
    have : (12 / δ + 9) * Φ = 4 / δ * Φ + 8 / δ * Φ + 3 * Φ + 6 * Φ := by ring
    linarith
  have := mul_le_mul_of_nonneg_left k2 hM
  linarith

lemma p6_X (x0 a s ℓ T : ℝ) (hx0 : 0 ≤ x0) (ha : 0 < a) (hs : 0 < s) (hsa : s ≤ a) (hℓ : 1 ≤ ℓ)
    (ha4 : a ^ 4 ≤ T ^ 2) (hT : 1 ≤ T) :
    x0 * (a ^ 2 * s ^ 2 / ℓ) + 1 ≤ (x0 + 1) * T ^ 2 := by
  have h1 : a ^ 2 * s ^ 2 / ℓ ≤ a ^ 4 := by
    rw [div_le_iff₀ (by linarith)]
    have h2 : s ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hs.le hsa 2
    have h3 : a ^ 2 * s ^ 2 ≤ a ^ 2 * a ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : a ^ 4 ≤ a ^ 4 * ℓ := le_mul_of_one_le_right (by positivity) hℓ
    have e : a ^ 2 * a ^ 2 = a ^ 4 := by ring
    linarith
  have h2 : (1 : ℝ) ≤ T ^ 2 := one_le_pow₀ hT
  have := mul_le_mul_of_nonneg_left (h1.trans ha4) hx0
  linarith

set_option maxHeartbeats 2000000 in
theorem proposition_6' (δ Δ : ℝ) (hδ : 0 < δ) (hδΔ : δ ≤ Δ) (α : ℝ) (hα : α ∈ Ioo (-1 : ℝ) 1) :
    ∃ C : ℝ, ∃ SA : (k : ℕ) → (ℝ → ℝ) → AliceStrategy (kCutGame k),
      ∀ c : ℝ, 0 < c → ∃ T₀ : ℕ, ∀ k : ℕ, 3 ≤ k → ∀ T : ℕ, T₀ ≤ T →
        ∀ vA vB : ℝ → ℝ, IsDensity δ Δ vA → IsDensity δ Δ vB →
          ∀ SB : BobStrategy (kCutGame k),
            regB (kCutGame k) vB (SA k vA) SB T ≤ c * (T : ℝ) ^ α →
              regA (kCutGame k) vA vB (SA k vA) SB T ≤ C * (T : ℝ) ^ ((3 + α) / 4) * (k : ℝ) ^ ((3 : ℝ) / 4) * Real.log (T : ℝ) ^ ((1 : ℝ) / 2) := by
  obtain ⟨hα1, hα2⟩ := hα
  set K0 := Real.log (240 * Δ / δ ^ 2 + 1) with hK0
  refine ⟨(2 * K0 + 5) * (12 / δ + 9) + 16 * Δ ^ 2 / δ + 1,
    fun k vA => algK (P6 δ Δ α k) k vA, ?_⟩
  intro c hc
  have hev := (ev_logpow (6 * Δ) (1 / 2) ((1 - α) / 4) (by linarith)).and
    ((ev_log_ge (240 * c / δ ^ 2 + 1)).and ((ev_pow_ge (4 * c / δ) ((1 - α) / 2) (by linarith)).and
      (eventually_ge_atTop 3)))
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 hev
  refine ⟨T₀, ?_⟩
  intro k hk T hT vA vB hvA hvB SB hBc
  beta_reduce at hBc ⊢
  obtain ⟨hev1, hev2, hev3, hT3⟩ := hT₀ T hT
  have hΔ1 := dens_one_le_Delta hvA
  have hTr : (3 : ℝ) ≤ T := by exact_mod_cast hT3
  have hT0 : (0 : ℝ) < T := by linarith
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  set ℓ := Real.log T with hℓ
  have hℓ1 : 1 ≤ ℓ := one_le_log_of_ge3 hTr
  set a := (T : ℝ) ^ ((1 - α) / 4) with ha
  set s := (k : ℝ) ^ ((1 : ℝ) / 4) with hs
  set r := ℓ ^ ((1 : ℝ) / 2) with hr
  have ha0 : 0 < a := Real.rpow_pos_of_pos hT0 _
  have hs0 : 0 < s := Real.rpow_pos_of_pos hk0 _
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by linarith) _
  have hrr : r ^ 2 = ℓ := by
    rw [hr, rpow_pow_nat (by linarith)]; norm_num
  have hr1 : 1 ≤ r := Real.one_le_rpow hℓ1 (by norm_num)
  have hs4 : s ^ 4 = k := by rw [hs, rpow_pow_nat hk0.le]; norm_num
  have hs1 : 1 ≤ s := Real.one_le_rpow (by linarith) (by norm_num)
  have ha4 : a ^ 4 = (T : ℝ) ^ (1 - α) := by rw [ha, rpow_pow_nat hT0.le]; ring_nf
  have ha2 : a ^ 2 = (T : ℝ) ^ ((1 - α) / 2) := by rw [ha, rpow_pow_nat hT0.le]; ring_nf
  have hTα : (T : ℝ) ^ α * a ^ 4 = T := by
    rw [ha4, ← Real.rpow_add hT0]; simp
  have hT1α : (T : ℝ) ^ ((1 + α) / 2) * a ^ 2 = T := by
    rw [ha2, ← Real.rpow_add hT0]; ring_nf; simp
  have hT3α : (T : ℝ) ^ ((3 + α) / 4) * a = T := by
    rw [ha, ← Real.rpow_add hT0]; ring_nf; simp
  have hk2 : (k : ℝ) ^ ((1 : ℝ) / 2) = s ^ 2 := by rw [hs, rpow_pow_nat hk0.le]; norm_num
  have hk34 : (k : ℝ) ^ ((3 : ℝ) / 4) = s ^ 3 := by rw [hs, rpow_pow_nat hk0.le]; norm_num
  have haT : a ^ 2 ≤ T := by
    rw [ha2]
    calc (T : ℝ) ^ ((1 - α) / 2) ≤ (T : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = T := Real.rpow_one _
  have ha4T : a ^ 4 ≤ (T : ℝ) ^ 2 := by
    rw [ha4]
    calc (T : ℝ) ^ (1 - α) ≤ (T : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = (T : ℝ) ^ 2 := by norm_num
  -- eventual facts
  have hra : 6 * Δ * r ≤ a := hev1
  have hra' : r ≤ a := by
    have : r ≤ 6 * Δ * r := le_mul_of_one_le_left hr0.le (by linarith)
    linarith
  have hcℓ : 240 * c / δ ^ 2 ≤ ℓ := by linarith
  have hca : 4 * c / δ ≤ a ^ 2 := by rw [ha2]; exact hev3
  -- the target quantity
  set Φ := (T : ℝ) / a * s ^ 3 * r with hΦ
  have hΦ0 : 0 < Φ := by positivity
  have htarget : (T : ℝ) ^ ((3 + α) / 4) * (k : ℝ) ^ ((3 : ℝ) / 4) * Real.log (T : ℝ) ^ ((1 : ℝ) / 2) = Φ := by
    rw [hk34, ← hℓ, ← hr, hΦ]
    have : (T : ℝ) ^ ((3 + α) / 4) = T / a := by rw [eq_div_iff ha0.ne']; exact hT3α
    rw [this]
  set C := (2 * K0 + 5) * (12 / δ + 9) + 16 * Δ ^ 2 / δ + 1 with hC
  have hK00 : 0 ≤ K0 := Real.log_nonneg (by have : 0 ≤ 240 * Δ / δ ^ 2 := by positivity
                                            linarith)
  have hC1 : 1 ≤ C := by
    have : 0 ≤ (2 * K0 + 5) * (12 / δ + 9) := by positivity
    have : 0 ≤ 16 * Δ ^ 2 / δ := by positivity
    linarith
  rw [mul_assoc, mul_assoc, ← mul_assoc ((T : ℝ) ^ ((3 + α) / 4)), htarget]
  by_cases htriv : (T : ℝ) ≤ Φ
  · have h1 := regA_le_T (vB := vB) hvA hδ k (algK (P6 δ Δ α k) k vA) SB T
    have h2 : Φ ≤ C * Φ := le_mul_of_one_le_left hΦ0.le hC1
    linarith
  push Not at htriv
  -- nontrivial regime: `s³ r < a`
  have hsra : s ^ 3 * r < a := by
    rw [hΦ] at htriv
    have : (T : ℝ) / a * (s ^ 3 * r) < T / a * a := by
      rw [div_mul_cancel₀ _ ha0.ne']; linarith
    exact lt_of_mul_lt_mul_left this (by positivity)
  have hss3 : s ≤ s ^ 3 := by
    calc s = s * 1 := (mul_one s).symm
      _ ≤ s * s ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hs1) hs0.le
      _ = s ^ 3 := by ring
  have hs3 : 1 ≤ s ^ 3 := one_le_pow₀ hs1
  have hsa : s < a := by
    have : s ^ 3 ≤ s ^ 3 * r := le_mul_of_one_le_right (by positivity) hr1
    linarith
  -- apply the general bound
  set η := r / (a * s) with hη
  have hη0 : 0 < η := by positivity
  set R := ⌈(T : ℝ) ^ ((1 + α) / 2) * (k : ℝ) ^ ((1 : ℝ) / 2)⌉₊ + 1 with hR
  have hRlow : (T : ℝ) / a ^ 2 * s ^ 2 ≤ R := by
    have e : (T : ℝ) ^ ((1 + α) / 2) * (k : ℝ) ^ ((1 : ℝ) / 2) = T / a ^ 2 * s ^ 2 := by
      rw [hk2]
      have : (T : ℝ) ^ ((1 + α) / 2) = T / a ^ 2 := by rw [eq_div_iff (by positivity)]; exact hT1α
      rw [this]
    rw [hR]; push_cast
    rw [← e]
    have := Nat.le_ceil ((T : ℝ) ^ ((1 + α) / 2) * (k : ℝ) ^ ((1 : ℝ) / 2))
    linarith
  have hRup : (R : ℝ) ≤ T / a ^ 2 * s ^ 2 + 2 := by
    have e : (T : ℝ) ^ ((1 + α) / 2) * (k : ℝ) ^ ((1 : ℝ) / 2) = T / a ^ 2 * s ^ 2 := by
      rw [hk2]
      have : (T : ℝ) ^ ((1 + α) / 2) = T / a ^ 2 := by rw [eq_div_iff (by positivity)]; exact hT1α
      rw [this]
    rw [hR]; push_cast
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (T : ℝ) ^ ((1 + α) / 2) * (k : ℝ) ^ ((1 : ℝ) / 2) by
      positivity)
    rw [e] at this ⊢
    linarith
  have hR0 : (0 : ℝ) < R := by positivity
  set B := regB (kCutGame k) vB (algK (P6 δ Δ α k) k vA) SB T with hB
  have hB0 : 0 ≤ B := regB_nonneg _ _ _ _
  have hBc' : B ≤ c * (T / a ^ 4) := by
    have : (T : ℝ) ^ α = T / a ^ 4 := by rw [eq_div_iff (by positivity)]; exact hTα
    rw [← this]; exact hBc
  have hτ : B / R ≤ (δ * η) ^ 2 / 240 := by
    rw [div_le_iff₀ hR0]
    have e : (δ * η) ^ 2 / 240 * (T / a ^ 2 * s ^ 2) = δ ^ 2 * ℓ / 240 * (T / a ^ 4) := by
      rw [hη, ← hrr]; field_simp
    have h1 : (δ * η) ^ 2 / 240 * (T / a ^ 2 * s ^ 2) ≤ (δ * η) ^ 2 / 240 * R :=
      mul_le_mul_of_nonneg_left hRlow (by positivity)
    have h2 : c * (T / a ^ 4) ≤ δ ^ 2 * ℓ / 240 * (T / a ^ 4) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [div_le_iff₀ (by positivity)] at hcℓ
      linarith
    linarith
  have h6 : 6 * (Δ * η) ≤ 1 := by
    rw [hη]
    rw [show 6 * (Δ * (r / (a * s))) = 6 * Δ * r / (a * s) by ring, div_le_one (by positivity)]
    have : a ≤ a * s := le_mul_of_one_le_right ha0.le hs1
    linarith
  have hbound := algK_bound hvA hvB hδ (P6 δ Δ α k) k hk SB T η R rfl (by omega) hη0 h6 hτ
  -- term 1
  have e1 : 4 / (δ * η) = 4 / δ * (a * s / r) := by rw [hη]; field_simp
  have hX : 240 * Δ / (δ * η) ^ 2 + 1 ≤ (240 * Δ / δ ^ 2 + 1) * (T : ℝ) ^ 2 := by
    have e : 240 * Δ / (δ * η) ^ 2 = 240 * Δ / δ ^ 2 * (a ^ 2 * s ^ 2 / ℓ) := by
      rw [hη, ← hrr]; field_simp
    rw [e]
    exact p6_X _ a s ℓ T (by positivity) ha0 hs0 hsa.le hℓ1 ha4T (by linarith)
  have hlog : 2 * Real.log (240 * Δ / (δ * η) ^ 2 + 1) + 1 ≤ (2 * K0 + 5) * ℓ := by
    have hpos : 0 < 240 * Δ / (δ * η) ^ 2 + 1 := by positivity
    have h1 := Real.log_le_log hpos hX
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
    push_cast at h1
    rw [← hK0, ← hℓ] at h1
    have : K0 ≤ K0 * ℓ := le_mul_of_one_le_right hK00 hℓ1
    linarith
  have hlog0 : 0 ≤ 2 * Real.log (240 * Δ / (δ * η) ^ 2 + 1) + 1 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 240 * Δ / (δ * η) ^ 2 + 1 by
      have : 0 ≤ 240 * Δ / (δ * η) ^ 2 := by positivity
      linarith)
    linarith
  have hterm1 : (4 / (δ * η) + 3) * (2 * Real.log (240 * Δ / (δ * η) ^ 2 + 1) + 1) * R ≤
      (2 * K0 + 5) * (12 / δ + 9) * Φ := by
    rw [e1]
    have hA : 0 ≤ 4 / δ * (a * s / r) + 3 := by positivity
    have hlog' : 2 * Real.log (240 * Δ / (δ * η) ^ 2 + 1) + 1 ≤ (2 * K0 + 5) * r ^ 2 := by
      rw [hrr]; exact hlog
    calc (4 / δ * (a * s / r) + 3) * (2 * Real.log (240 * Δ / (δ * η) ^ 2 + 1) + 1) * R
        ≤ (4 / δ * (a * s / r) + 3) * ((2 * K0 + 5) * r ^ 2) * (T / a ^ 2 * s ^ 2 + 2) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hlog' hA) hRup hR0.le (by positivity)
      _ ≤ (2 * K0 + 5) * (12 / δ + 9) * Φ :=
          p6_t1 a s r T δ (2 * K0 + 5) ha0 hs1 hr1 hT0 hδ (by positivity) haT hra'
  -- term 2
  have hterm2 : (T : ℝ) * ((5 * k + 8) * (Δ * (2 * (Δ * η)) / δ)) ≤ 16 * Δ ^ 2 / δ * Φ := by
    have h1 : (5 * (k : ℝ) + 8) ≤ 8 * k := by linarith
    have e : (T : ℝ) * k * η = Φ := by
      rw [hη, hΦ, ← hs4]; field_simp
    have : (T : ℝ) * ((5 * k + 8) * (Δ * (2 * (Δ * η)) / δ)) = 2 * Δ ^ 2 / δ * (T * η * (5 * k + 8)) := by
      ring
    rw [this]
    have h2 : (T : ℝ) * η * (5 * k + 8) ≤ T * η * (8 * k) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 2 * Δ ^ 2 / δ * (T * η * (5 * k + 8)) ≤ 2 * Δ ^ 2 / δ * (T * η * (8 * k)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : 2 * Δ ^ 2 / δ * (T * η * (8 * k)) = 16 * Δ ^ 2 / δ * (T * k * η) := by ring
    rw [h4, e] at h3
    exact h3
  -- term 3
  have hterm3 : B / (δ * η / 4) ≤ Φ := by
    rw [div_le_iff₀ (by positivity)]
    have e : Φ * (δ * η / 4) = δ / 4 * (T / a ^ 4) * (s ^ 2 * a ^ 2 * ℓ) := by
      rw [hΦ, hη, ← hrr]; field_simp
    rw [e]
    have h1 : 4 * c / δ ≤ s ^ 2 * a ^ 2 * ℓ := by
      have : a ^ 2 ≤ s ^ 2 * a ^ 2 * ℓ := by
        have h1 : 1 ≤ s ^ 2 * ℓ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hs1) hℓ1
        have h2 : a ^ 2 ≤ a ^ 2 * (s ^ 2 * ℓ) := le_mul_of_one_le_right (by positivity) h1
        have e : a ^ 2 * (s ^ 2 * ℓ) = s ^ 2 * a ^ 2 * ℓ := by ring
        linarith
      linarith
    have h2 : c ≤ δ / 4 * (s ^ 2 * a ^ 2 * ℓ) := by
      rw [div_le_iff₀ hδ] at h1; linarith
    have h3 : c * (T / a ^ 4) ≤ δ / 4 * (s ^ 2 * a ^ 2 * ℓ) * (T / a ^ 4) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    linarith
  have hfin : (2 * K0 + 5) * (12 / δ + 9) * Φ + 16 * Δ ^ 2 / δ * Φ + Φ = C * Φ := by
    rw [hC]; ring
  linarith

end Aux

end DuelingMultiPieces

open DuelingMultiPieces MeasureTheory Set in
theorem solution (δ Δ : ℝ) (hδ : 0 < δ) (hδΔ : δ ≤ Δ) (α : ℝ) (hα : α ∈ Ioo (-1 : ℝ) 1) :
    ∃ C : ℝ, ∃ SA : (k : ℕ) → (ℝ → ℝ) → AliceStrategy (kCutGame k),
      ∀ c : ℝ, 0 < c → ∃ T₀ : ℕ, ∀ k : ℕ, 3 ≤ k → ∀ T : ℕ, T₀ ≤ T →
        ∀ vA vB : ℝ → ℝ, IsDensity δ Δ vA → IsDensity δ Δ vB →
          ∀ SB : BobStrategy (kCutGame k),
            regB (kCutGame k) vB (SA k vA) SB T ≤ c * (T : ℝ) ^ α →
              regA (kCutGame k) vA vB (SA k vA) SB T ≤ C * (T : ℝ) ^ ((3 + α) / 4) * (k : ℝ) ^ ((3 : ℝ) / 4) * Real.log (T : ℝ) ^ ((1 : ℝ) / 2) :=
  DuelingMultiPieces.Aux.proposition_6' δ Δ hδ hδΔ α hα
