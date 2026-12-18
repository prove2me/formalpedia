-- Prove2me | solution 1 for DuelingMultiPieces.proposition_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:51:24.957536+00:00
-- url     : https://prove2.me/submissions/d8f1cba3-c5e5-4469-a5b9-d4b54883e17c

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

lemma zg_mem (p : P2) (hM : 1 ≤ p.M) (i : ℕ) (hi : i ≤ p.M) : zg p i ∈ Icc (0 : ℝ) 1 := by
  unfold zg
  have hMr : (0 : ℝ) < p.M := by exact_mod_cast hM
  constructor
  · positivity
  · rw [div_le_one hMr]; exact_mod_cast hi

/-- The binary-search invariant. -/
def BInv (vB : ℝ → ℝ) (z τ : ℝ) (n : ℕ) (lh : ℝ × ℝ) : Prop :=
  z ≤ lh.1 ∧ lh.1 ≤ lh.2 ∧ lh.2 ≤ 1 ∧ lh.2 - lh.1 = (1 - z) / 2 ^ n ∧
    ival vB z lh.1 ≤ 1 / 2 + τ ∧ (lh.2 = 1 ∨ 1 / 2 - τ ≤ ival vB z lh.2)

lemma explore_act_eq (P : ℕ → P2) (vA : ℝ → ℝ) (SB : BobStrategy (kCutGame 2)) (T i n r : ℕ)
    (hR : 1 ≤ (P T).R) (hn : n < (P T).L) (hi : i ≤ (P T).M) (hr : r < (P T).R) :
    aliceAct (kCutGame 2) (alg2 P vA) SB T ((i * (P T).L + n) * (P T).R + r) =
      mk2 (zg (P T) i) (((bst (P T) (fun j => bobBin (kCutGame 2) (alg2 P vA) SB T j) i n).1 +
        (bst (P T) (fun j => bobBin (kCutGame 2) (alg2 P vA) SB T j) i n).2) / 2) := by
  rw [alg2_act]
  have hlt : (i * (P T).L + n) * (P T).R + r < E2 (P T) := by
    unfold E2
    have h1 : (i * (P T).L + n) * (P T).R + r < (i * (P T).L + n + 1) * (P T).R := by nlinarith
    have h2 : (i * (P T).L + n + 1) * (P T).R ≤ (P T).M * (P T).L * (P T).R + (P T).L * (P T).R := by
      have : i * (P T).L + n + 1 ≤ (P T).M * (P T).L + (P T).L := by nlinarith
      nlinarith
    nlinarith
  rw [if_pos hlt]
  unfold exploreAct
  have hq : ((i * (P T).L + n) * (P T).R + r) / (P T).R = i * (P T).L + n := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, zero_add]
  have hL : 0 < (P T).L := by omega
  simp only [hq]
  have h1 : (i * (P T).L + n) / (P T).L = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hn, zero_add]
  have h2 : (i * (P T).L + n) % (P T).L = n := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hn]
  rw [h1, h2]

lemma bst_inv {δ Δ : ℝ} {vB : ℝ → ℝ} (hvB : IsDensity δ Δ vB) (hδ : 0 < δ) (P : ℕ → P2)
    (vA : ℝ → ℝ) (SB : BobStrategy (kCutGame 2)) (T : ℕ) (hR : 1 ≤ (P T).R) (hM : 1 ≤ (P T).M)
    (hE : E2 (P T) ≤ T) (i : ℕ) (hi : i ≤ (P T).M) :
    ∀ n ≤ (P T).L, BInv vB (zg (P T) i) (regB (kCutGame 2) vB (alg2 P vA) SB T / (P T).R) n
      (bst (P T) (fun j => bobBin (kCutGame 2) (alg2 P vA) SB T j) i n) := by
  set τ := regB (kCutGame 2) vB (alg2 P vA) SB T / (P T).R with hτ
  have hτ0 : 0 ≤ τ := div_nonneg (regB_nonneg _ _ _ _) (by positivity)
  have hz := zg_mem (P T) hM i hi
  intro n hn
  induction n with
  | zero =>
    show BInv vB (zg (P T) i) τ 0 (zg (P T) i, 1)
    unfold BInv
    dsimp only
    refine ⟨le_rfl, hz.2, le_rfl, by simp, ?_, Or.inl rfl⟩
    rw [ival_self]; linarith
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (by omega)
    set lo := (bst (P T) (fun j => bobBin (kCutGame 2) (alg2 P vA) SB T j) i n).1
    set hi' := (bst (P T) (fun j => bobBin (kCutGame 2) (alg2 P vA) SB T j) i n).2
    set mid := (lo + hi') / 2 with hmid
    have hzm : zg (P T) i ≤ mid := by rw [hmid]; linarith
    have hm1 : mid ≤ 1 := by rw [hmid]; linarith
    have hval := mk2_val (zg (P T) i) mid hz.1 hzm hm1
    have hinfo := step_info hvB P vA SB T (i * (P T).L + n) hR (by
        unfold E2 at hE
        have : (i * (P T).L + n + 1) * (P T).R ≤ ((P T).M + 1) * (P T).L * (P T).R := by
          apply Nat.mul_le_mul_right; nlinarith
        omega) (mk2 (zg (P T) i) mid)
      (fun r hr => explore_act_eq P vA SB T i n r hR (by omega) hi hr)
    rw [hval.1, hval.2] at hinfo
    have hpow : (1 - zg (P T) i) / 2 ^ (n + 1) = ((1 - zg (P T) i) / 2 ^ n) / 2 := by
      rw [pow_succ]; ring
    have hbst : bst (P T) (fun j => bobBin (kCutGame 2) (alg2 P vA) SB T j) i (n + 1) =
        if maj (P T) (fun j => bobBin (kCutGame 2) (alg2 P vA) SB T j) (i * (P T).L + n)
        then (lo, mid) else (mid, hi') := rfl
    rw [hbst]
    unfold BInv
    split_ifs with hmaj
    · have := hinfo.1 hmaj
      dsimp only
      refine ⟨h1, by rw [hmid]; linarith, hm1, ?_, h5, Or.inr this⟩
      rw [hpow, ← h4, hmid]; ring
    · have := hinfo.2 (by simpa using hmaj)
      dsimp only
      refine ⟨hzm, by rw [hmid]; linarith, h3, ?_, this, h6⟩
      rw [hpow, ← h4, hmid]; ring

/-! ### Approximation of the Stackelberg value by the candidates -/

section Approx

variable {δ Δ : ℝ} {vA vB : ℝ → ℝ}

lemma ival_le_of_le (hv : IsDensity δ Δ vA) (hδ : 0 < δ) {a b c : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) (hbc : b ≤ c) :
    ival vA a b ≤ ival vA a c := by
  have := ival_mono_right hv ha hb hc hbc; nlinarith

/-- The `A`-candidate of a block nearly captures every interval `[z, x]` that Bob values at most
`1/2`. -/
lemma candA_lower (hvA : IsDensity δ Δ vA) (hvB : IsDensity δ Δ vB) (hδ : 0 < δ)
    (z τ s W : ℝ) (L : ℕ) (lh : ℝ × ℝ) (hz : z ∈ Icc (0 : ℝ) 1) (hτ : 0 ≤ τ) (hs : 0 ≤ s)
    (hW : (1 - z) / 2 ^ L ≤ W) (hinv : BInv vB z τ L lh) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1)
    (hzx : z ≤ x) (hBx : ival vB z x ≤ 1 / 2) :
    ival vA z x ≤ ival vA z (max z (lh.1 - s)) + Δ * (τ / δ + W + s) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hinv
  have hΔ : 0 < Δ := hδ.trans_le (le_trans (dens_delta_le_one hvA) (dens_one_le_Delta hvA))
  have hlo : lh.1 ∈ Icc (0 : ℝ) 1 := ⟨hz.1.trans h1, h2.trans h3⟩
  have hhi : lh.2 ∈ Icc (0 : ℝ) 1 := ⟨hz.1.trans (h1.trans h2), h3⟩
  -- `hi ≥ x - τ/δ`
  have hhix : x - τ / δ ≤ lh.2 := by
    rcases h6 with h6 | h6
    · rw [h6]; have : 0 ≤ τ / δ := div_nonneg hτ hδ.le; linarith [hx.2]
    · by_contra hcon
      push Not at hcon
      have hlt : lh.2 < x := by have : 0 ≤ τ / δ := div_nonneg hτ hδ.le; linarith
      have := ival_mono_right hvB hz hhi hx hlt.le
      have hd : δ * (x - lh.2) > τ := by
        have : x - lh.2 > τ / δ := by linarith
        rw [gt_iff_lt, div_lt_iff₀ hδ] at this; linarith
      linarith
  set y := max z (lh.1 - s) with hy
  have hy1 : z ≤ y := le_max_left _ _
  have hy2 : y ≤ 1 := max_le hz.2 (by linarith [hlo.2])
  have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hz.1.trans hy1, hy2⟩
  have hylow : x - (τ / δ + W + s) ≤ y := by
    have : lh.1 - s ≤ y := le_max_right _ _
    linarith
  rcases le_total x y with hxy | hxy
  · have := ival_le_of_le hvA hδ hz hx hyI hzx hxy
    have : 0 ≤ Δ * (τ / δ + W + s) := by
      have : 0 ≤ W := le_trans (by apply div_nonneg <;> [linarith [hz.2]; positivity]) hW
      have : 0 ≤ τ / δ := div_nonneg hτ hδ.le
      positivity
    linarith
  · rw [← ival_add hvA hz hyI hx]
    have := ival_upper hvA hyI hx hxy
    have : Δ * (x - y) ≤ Δ * (τ / δ + W + s) := by
      apply mul_le_mul_of_nonneg_left _ hΔ.le; linarith
    linarith

end Approx

end Aux

end DuelingMultiPieces

namespace DuelingMultiPieces

open MeasureTheory Set

namespace Aux

section Apx

variable {δ Δ : ℝ} {vA vB : ℝ → ℝ}

lemma ival_left_le (hv : IsDensity δ Δ vA) (hδ : 0 < δ) {a b c : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) :
    ival vA b c ≤ ival vA a c := by
  rw [← ival_add hv ha hb hc]
  have := ival_nonneg hv hδ ha hb hab
  linarith

lemma Delta_pos (hv : IsDensity δ Δ vA) (hδ : 0 < δ) : 0 < Δ :=
  hδ.trans_le (le_trans (dens_delta_le_one hv) (dens_one_le_Delta hv))

/-- `B`-candidate: Alice's complement of `[z, hi + s]` nearly captures every complement of an
interval `[z, x]` that Bob values at least `1/2`. Stated as an upper bound on `V_A[z, hi+s]`. -/
lemma candB_upper (hvA : IsDensity δ Δ vA) (hvB : IsDensity δ Δ vB) (hδ : 0 < δ)
    (z τ s W : ℝ) (L : ℕ) (lh : ℝ × ℝ) (hz : z ∈ Icc (0 : ℝ) 1) (hτ : 0 ≤ τ) (hs : 0 ≤ s)
    (hW : (1 - z) / 2 ^ L ≤ W) (hinv : BInv vB z τ L lh) (hfit : lh.2 + s ≤ 1)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hzx : z ≤ x) (hBx : 1 / 2 ≤ ival vB z x) :
    ival vA z (lh.2 + s) ≤ ival vA z x + Δ * (τ / δ + W + s) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hinv
  have hΔ := Delta_pos hvA hδ
  have hlo : lh.1 ∈ Icc (0 : ℝ) 1 := ⟨hz.1.trans h1, h2.trans h3⟩
  have hτδ : 0 ≤ τ / δ := div_nonneg hτ hδ.le
  -- `lo ≤ x + τ/δ`
  have hlox : lh.1 ≤ x + τ / δ := by
    by_contra hcon
    push Not at hcon
    have hlt : x < lh.1 := by linarith
    have := ival_mono_right hvB hz hx hlo hlt.le
    have hd : δ * (lh.1 - x) > τ := by
      have : lh.1 - x > τ / δ := by linarith
      rw [gt_iff_lt, div_lt_iff₀ hδ] at this; linarith
    linarith
  have hW0 : 0 ≤ W := le_trans (by apply div_nonneg <;> [linarith [hz.2]; positivity]) hW
  set y := lh.2 + s with hy
  have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hz.1], hfit⟩
  have hyx : y ≤ x + (τ / δ + W + s) := by rw [hy]; linarith
  rcases le_total y x with hxy | hxy
  · have := ival_mono_right hvA hz hyI hx hxy
    have : 0 ≤ Δ * (τ / δ + W + s) := by positivity
    have : 0 ≤ δ * (x - y) := mul_nonneg hδ.le (by linarith)
    linarith
  · rw [← ival_add hvA hz hx hyI]
    have := ival_upper hvA hx hyI hxy
    have : Δ * (y - x) ≤ Δ * (τ / δ + W + s) := by
      apply mul_le_mul_of_nonneg_left _ hΔ.le; linarith
    linarith

lemma binv_lo_le (hvB : IsDensity δ Δ vB) (hδ : 0 < δ) {z τ : ℝ} {L : ℕ} {lh : ℝ × ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1) (hτ : 0 ≤ τ) (hinv : BInv vB z τ L lh) (x : ℝ)
    (hx : x ∈ Icc (0 : ℝ) 1) (hBx : 1 / 2 ≤ ival vB z x) : lh.1 ≤ x + τ / δ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hinv
  have hlo : lh.1 ∈ Icc (0 : ℝ) 1 := ⟨hz.1.trans h1, h2.trans h3⟩
  by_contra hcon
  push Not at hcon
  have hτδ : 0 ≤ τ / δ := div_nonneg hτ hδ.le
  have hlt : x < lh.1 := by linarith
  have := ival_mono_right hvB hz hx hlo hlt.le
  have hd : δ * (lh.1 - x) > τ := by
    have : lh.1 - x > τ / δ := by linarith
    rw [gt_iff_lt, div_lt_iff₀ hδ] at this; linarith
  linarith

lemma zg_zero (p : P2) : zg p 0 = 0 := by simp [zg]

lemma candVal_false (hvA : IsDensity δ Δ vA) (p : P2) (ans : ℕ → Fin 2) (i : ℕ)
    (hz : zg p i ∈ Icc (0 : ℝ) 1) (hlo : (fin2 p ans i).1 ≤ 1) (hs : 0 ≤ p.s) :
    candVal p vA ans (i, false) = ival vA (zg p i) (max (zg p i) ((fin2 p ans i).1 - p.s)) := by
  unfold candVal
  simp only [true_or, if_true]
  unfold candCut candBin
  simp only [Bool.false_eq_true, if_false]
  exact (pv_mk2 hvA _ _ hz.1 (le_max_left _ _) (max_le hz.2 (by linarith))).1

lemma candVal_true (hvA : IsDensity δ Δ vA) (p : P2) (ans : ℕ → Fin 2) (i : ℕ)
    (hz : zg p i ∈ Icc (0 : ℝ) 1) (hzh : zg p i ≤ (fin2 p ans i).2 + p.s)
    (hfit : (fin2 p ans i).2 + p.s ≤ 1) :
    candVal p vA ans (i, true) = 1 - ival vA (zg p i) ((fin2 p ans i).2 + p.s) := by
  unfold candVal
  simp only [hfit, or_true, if_true]
  unfold candCut candBin
  simp only [if_true]
  exact (pv_mk2 hvA _ _ hz.1 hzh hfit).2

/-- **Approximation lemma.** If every block's binary search satisfies the invariant, the best
candidate is within `2Δ(1/M + τ/δ + 2^{-L} + s)` of Alice's Stackelberg value. -/
lemma stack_le_best (hvA : IsDensity δ Δ vA) (hvB : IsDensity δ Δ vB) (hδ : 0 < δ) (p : P2)
    (ans : ℕ → Fin 2) (τ : ℝ) (hτ : 0 ≤ τ) (hM : 1 ≤ p.M) (hs : 0 ≤ p.s)
    (hinv : ∀ i ≤ p.M, BInv vB (zg p i) τ p.L (fin2 p ans i)) :
    stackValue (kCutGame 2) vA vB ≤
      candVal p vA ans (best p vA ans) + 2 * Δ * (1 / p.M + τ / δ + 1 / 2 ^ p.L + p.s) := by
  have hΔ := Delta_pos hvA hδ
  have hMr : (0 : ℝ) < p.M := by exact_mod_cast hM
  have hτδ : 0 ≤ τ / δ := div_nonneg hτ hδ.le
  set W : ℝ := 1 / 2 ^ p.L with hWdef
  have hW0 : 0 ≤ W := by positivity
  have hWz : ∀ z : ℝ, 0 ≤ z → (1 - z) / 2 ^ p.L ≤ W := by
    intro z hz; rw [hWdef]; apply div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hbest := (best_spec p vA ans).2
  have hmem : ∀ i ≤ p.M, ∀ b : Bool, (i, b) ∈ (Finset.range (p.M + 1)) ×ˢ (Finset.univ : Finset Bool) := by
    intro i hi b; simp [Finset.mem_product]; omega
  set U := candVal p vA ans (best p vA ans)
  set e := Δ * (τ / δ + W + p.s) with he
  have he0 : 0 ≤ e := by positivity
  have hM1 : 0 ≤ Δ * (1 / (p.M : ℝ)) := by positivity
  apply stack_le_of
  intro x j hj
  obtain ⟨hx0, hx01, hx1⟩ := cut2_props x
  set x0 := x.1 0
  set x1 := x.1 1
  have hx0I : x0 ∈ Icc (0 : ℝ) 1 := ⟨hx0, hx01.trans hx1⟩
  have hx1I : x1 ∈ Icc (0 : ℝ) 1 := ⟨hx0.trans hx01, hx1⟩
  obtain ⟨hB1, hB0⟩ := pv_cut2 hvB x
  obtain ⟨hA1, hA0⟩ := pv_cut2 hvA x
  fin_cases j
  · -- Alice takes bin 0
    simp only [Fin.zero_eta, Fin.isValue, Fin.rev_zero] at hj ⊢
    change pieceValue vB (altPiece x.1 0) ≤ pieceValue vB (altPiece x.1 1) at hj
    rw [hB0, hB1] at hj
    rw [hA0]
    have hBx : 1 / 2 ≤ ival vB x0 x1 := by linarith
    set i := ⌊x0 * p.M⌋₊ with hi
    have hiM : i ≤ p.M := Nat.floor_le_of_le (mul_le_of_le_one_left hMr.le hx0I.2)
    have hz := zg_mem p hM i hiM
    have hzx : zg p i ≤ x0 := by
      unfold zg; rw [div_le_iff₀ hMr]; exact Nat.floor_le (by positivity)
    have hxz : x0 - zg p i ≤ 1 / p.M := by
      unfold zg
      have := Nat.lt_floor_add_one (x0 * p.M)
      rw [← hi] at this
      have e1 : x0 - (i : ℝ) / p.M = (x0 * p.M - i) / p.M := by field_simp
      rw [e1]
      apply div_le_div_of_nonneg_right (by linarith) hMr.le
    have hBz : 1 / 2 ≤ ival vB (zg p i) x1 := le_trans hBx (ival_left_le hvB hδ hz hx0I hx1I hzx)
    have hAzx : ival vA (zg p i) x1 ≤ Δ * (1 / p.M) + ival vA x0 x1 := by
      rw [← ival_add hvA hz hx0I hx1I]
      have := ival_upper hvA hz hx0I hzx
      have : Δ * (x0 - zg p i) ≤ Δ * (1 / p.M) := mul_le_mul_of_nonneg_left hxz hΔ.le
      linarith
    have hinvi := hinv i hiM
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hinvi
    have hlo := binv_lo_le hvB hδ hz hτ (hinv i hiM) x1 hx1I hBz
    by_cases hfit : (fin2 p ans i).2 + p.s ≤ 1
    · have hc := candB_upper hvA hvB hδ (zg p i) τ p.s W p.L (fin2 p ans i) hz hτ hs (hWz _ hz.1)
        (hinv i hiM) hfit x1 hx1I (hzx.trans hx01) hBz
      have hv := candVal_true hvA p ans i hz (by linarith) hfit
      have := hbest (i, true) (hmem i hiM true)
      rw [hv] at this
      linarith
    · push Not at hfit
      -- `x1` is close to `1`
      have hx1big : 1 - x1 ≤ τ / δ + W + p.s := by
        have := hWz _ hz.1; linarith
      have hA1' : ival vA x1 1 ≤ e := by
        have := ival_upper hvA hx1I ⟨zero_le_one, le_rfl⟩ hx1
        have : Δ * (1 - x1) ≤ e := mul_le_mul_of_nonneg_left hx1big hΔ.le
        linarith
      have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      have hsplitA : ival vA 0 x0 + ival vA x0 x1 + ival vA x1 1 = 1 := by
        rw [ival_add hvA h01 hx0I hx1I, ival_add hvA h01 hx1I h11, ival_total hvA]
      have hsplitB : ival vB 0 x0 + ival vB x0 x1 + ival vB x1 1 = 1 := by
        rw [ival_add hvB h01 hx0I hx1I, ival_add hvB h01 hx1I h11, ival_total hvB]
      have hB10 := ival_nonneg hvB hδ hx1I h11 hx1
      have hB0x : ival vB 0 x0 ≤ 1 / 2 := by linarith
      have hz0 := zg_mem p hM 0 (Nat.zero_le _)
      rw [zg_zero] at hz0
      have hinv0 := hinv 0 (Nat.zero_le _)
      rw [zg_zero] at hinv0
      have hc := candA_lower hvA hvB hδ 0 τ p.s W p.L (fin2 p ans 0) hz0 hτ hs (hWz 0 le_rfl)
        hinv0 x0 hx0I hx0 hB0x
      have hv := candVal_false hvA p ans 0 (zg_mem p hM 0 (Nat.zero_le _)) (hinv0.2.1.trans hinv0.2.2.1) hs
      rw [zg_zero] at hv
      have := hbest (0, false) (hmem 0 (Nat.zero_le _) false)
      rw [hv] at this
      linarith
  · -- Alice takes bin 1
    simp only [Fin.mk_one, Fin.isValue] at hj ⊢
    change pieceValue vB (altPiece x.1 1) ≤ pieceValue vB (altPiece x.1 0) at hj
    rw [hB0, hB1] at hj
    rw [hA1]
    have hBx : ival vB x0 x1 ≤ 1 / 2 := by linarith
    set i := ⌈x0 * p.M⌉₊ with hi
    have hiM : i ≤ p.M := Nat.ceil_le.2 (mul_le_of_le_one_left hMr.le hx0I.2)
    have hz := zg_mem p hM i hiM
    have hzx : x0 ≤ zg p i := by
      unfold zg; rw [le_div_iff₀ hMr]; exact Nat.le_ceil _
    have hxz : zg p i - x0 ≤ 1 / p.M := by
      unfold zg
      have := Nat.ceil_lt_add_one (show 0 ≤ x0 * p.M by positivity)
      rw [← hi] at this
      have e1 : (i : ℝ) / p.M - x0 = (i - x0 * p.M) / p.M := by field_simp
      rw [e1]
      apply div_le_div_of_nonneg_right (by linarith) hMr.le
    have hinvi := hinv i hiM
    have hv := candVal_false hvA p ans i hz (hinvi.2.1.trans hinvi.2.2.1) hs
    have hbi := hbest (i, false) (hmem i hiM false)
    rw [hv] at hbi
    have hcand0 : 0 ≤ ival vA (zg p i) (max (zg p i) ((fin2 p ans i).1 - p.s)) :=
      ival_nonneg hvA hδ hz ⟨hz.1.trans (le_max_left _ _), max_le hz.2 (by linarith [hinvi.2.2.1, hinvi.2.1])⟩
        (le_max_left _ _)
    rcases le_total (zg p i) x1 with hzx1 | hzx1
    · have hBz : ival vB (zg p i) x1 ≤ 1 / 2 := le_trans (ival_left_le hvB hδ hx0I hz hx1I hzx) hBx
      have hc := candA_lower hvA hvB hδ (zg p i) τ p.s W p.L (fin2 p ans i) hz hτ hs (hWz _ hz.1)
        hinvi x1 hx1I hzx1 hBz
      rw [← ival_add hvA hx0I hz hx1I]
      have := ival_upper hvA hx0I hz hzx
      have : Δ * (zg p i - x0) ≤ Δ * (1 / p.M) := mul_le_mul_of_nonneg_left hxz hΔ.le
      linarith
    · have := ival_upper hvA hx0I hx1I hx01
      have : Δ * (x1 - x0) ≤ Δ * (1 / p.M) :=
        mul_le_mul_of_nonneg_left (by linarith) hΔ.le
      linarith

end Apx

end Aux

end DuelingMultiPieces

namespace DuelingMultiPieces

open MeasureTheory Set

namespace Aux

section Reg

variable {δ Δ : ℝ} {vA vB : ℝ → ℝ}

/-- Validity of a candidate. -/
def CandOK (p : P2) (ans : ℕ → Fin 2) (c : ℕ × Bool) : Prop :=
  c.2 = false ∨ (fin2 p ans c.1).2 + p.s ≤ 1

/-- **Margin.** Bob strictly prefers (by `δ s`) the bin Alice intends for him. -/
lemma cand_margin (hvB : IsDensity δ Δ vB) (hδ : 0 < δ) (p : P2) (ans : ℕ → Fin 2)
    (c : ℕ × Bool) (hM : 1 ≤ p.M) (hc : c.1 ≤ p.M) (hok : CandOK p ans c) (τ : ℝ)
    (hinv : BInv vB (zg p c.1) τ p.L (fin2 p ans c.1)) (hs : 0 < p.s) (hδs : δ * p.s ≤ 1)
    (hτ : τ ≤ δ * p.s / 2) :
    pieceValue vB (altPiece (candCut p ans c.1 c.2).1 (candBin c.2)) + δ * p.s ≤
      pieceValue vB (altPiece (candCut p ans c.1 c.2).1 (candBin c.2).rev) := by
  have hz := zg_mem p hM c.1 hc
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hinv
  obtain ⟨i, b⟩ := c
  simp only at hz h1 h2 h3 h4 h5 h6 ⊢
  cases b with
  | false =>
    unfold candCut candBin
    simp only [Bool.false_eq_true, if_false]
    set y := max (zg p i) ((fin2 p ans i).1 - p.s) with hy
    have hzy : zg p i ≤ y := le_max_left _ _
    have hy1 : y ≤ 1 := max_le hz.2 (by linarith)
    have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hz.1.trans hzy, hy1⟩
    obtain ⟨e1, e0⟩ := pv_mk2 hvB (zg p i) y hz.1 hzy hy1
    have hrev : (1 : Fin 2).rev = 0 := rfl
    rw [hrev, e1, e0]
    rcases le_total ((fin2 p ans i).1 - p.s) (zg p i) with hc' | hc'
    · have : y = zg p i := max_eq_left hc'
      rw [this, ival_self]; linarith
    · have hyv : y = (fin2 p ans i).1 - p.s := max_eq_right hc'
      have hlo : (fin2 p ans i).1 ∈ Icc (0 : ℝ) 1 := ⟨hz.1.trans h1, h2.trans h3⟩
      have key := ival_mono_right hvB hz hyI hlo (by linarith)
      rw [hyv, show (fin2 p ans i).1 - ((fin2 p ans i).1 - p.s) = p.s by ring] at key
      rw [hyv]
      linarith
  | true =>
    have hfit : (fin2 p ans i).2 + p.s ≤ 1 := by
      rcases hok with h | h
      · simp at h
      · exact h
    unfold candCut candBin
    simp only [if_true]
    have hzh : zg p i ≤ (fin2 p ans i).2 + p.s := by linarith
    obtain ⟨e1, e0⟩ := pv_mk2 hvB (zg p i) _ hz.1 hzh hfit
    have hrev : (0 : Fin 2).rev = 1 := rfl
    rw [hrev, e1, e0]
    have hhi : (fin2 p ans i).2 ∈ Icc (0 : ℝ) 1 := ⟨hz.1.trans (h1.trans h2), h3⟩
    have h6' : 1 / 2 - τ ≤ ival vB (zg p i) (fin2 p ans i).2 := by
      rcases h6 with h | h
      · exfalso; linarith
      · exact h
    have key := ival_mono_right hvB hz hhi ⟨by linarith [hhi.1], hfit⟩ (by linarith)
    rw [show (fin2 p ans i).2 + p.s - (fin2 p ans i).2 = p.s by ring] at key
    linarith

lemma candVal_of_ok (p : P2) (ans : ℕ → Fin 2) (c : ℕ × Bool) (hok : CandOK p ans c) :
    candVal p vA ans c = pieceValue vA (altPiece (candCut p ans c.1 c.2).1 (candBin c.2)) := by
  unfold candVal; exact if_pos hok

lemma best_ok (hvA : IsDensity δ Δ vA) (hδ : 0 < δ) (p : P2) (ans : ℕ → Fin 2) :
    CandOK p ans (best p vA ans) ∧ 0 ≤ candVal p vA ans (best p vA ans) ∧
      (best p vA ans).1 ≤ p.M := by
  have hb := best_spec p vA ans
  have h0 := hb.2 (0, false) (by simp)
  have hc0 : 0 ≤ candVal p vA ans (0, false) := by
    rw [candVal_of_ok p ans (0, false) (Or.inl rfl)]
    exact pv_nonneg_dens hvA hδ _ _
  have hmem := hb.1
  simp only [Finset.mem_product, Finset.mem_range] at hmem
  refine ⟨?_, hc0.trans h0, by omega⟩
  by_contra hno
  have : candVal p vA ans (best p vA ans) = -1 := by unfold candVal; exact if_neg hno
  linarith

/-- **Regret of the two-cut algorithm.** -/
theorem alg2_regret (hvA : IsDensity δ Δ vA) (hvB : IsDensity δ Δ vB) (hδ : 0 < δ)
    (P : ℕ → P2) (SB : BobStrategy (kCutGame 2)) (T : ℕ) (hR : 1 ≤ (P T).R) (hM : 1 ≤ (P T).M)
    (hE : E2 (P T) ≤ T) (hs : 0 < (P T).s) (hδs : δ * (P T).s ≤ 1)
    (hτ : regB (kCutGame 2) vB (alg2 P vA) SB T / (P T).R ≤ δ * (P T).s / 2) :
    regA (kCutGame 2) vA vB (alg2 P vA) SB T ≤
      (E2 (P T) : ℝ) + T * (2 * Δ * (1 / (P T).M +
        regB (kCutGame 2) vB (alg2 P vA) SB T / (P T).R / δ + 1 / 2 ^ (P T).L + (P T).s)) +
        regB (kCutGame 2) vB (alg2 P vA) SB T / (δ * (P T).s) := by
  set p := P T with hp
  set B := regB (kCutGame 2) vB (alg2 P vA) SB T with hB
  set τ := B / p.R with hτdef
  set ans : ℕ → Fin 2 := fun j => bobBin (kCutGame 2) (alg2 P vA) SB T j with hans
  set ans' := restr (E2 p) ans with hans'
  have hB0 : 0 ≤ B := regB_nonneg _ _ _ _
  have hRr : (0 : ℝ) < p.R := by exact_mod_cast hR
  have hτ0 : 0 ≤ τ := div_nonneg hB0 hRr.le
  have hΔ := Delta_pos hvA hδ
  have hagree : ∀ j < E2 p, ans' j = ans j := fun j hj => by simp [hans', restr, hj]
  have hinv : ∀ i ≤ p.M, BInv vB (zg p i) τ p.L (fin2 p ans' i) := by
    intro i hi
    rw [fin2_congr p ans' ans i hi hagree]
    exact bst_inv hvB hδ P vA SB T hR hM hE i hi p.L le_rfl
  set err := 2 * Δ * (1 / p.M + τ / δ + 1 / 2 ^ p.L + p.s) with herr
  have herr0 : 0 ≤ err := by positivity
  have happrox := stack_le_best hvA hvB hδ p ans' τ hτ0 hM hs.le hinv
  set c := best p vA ans' with hc
  obtain ⟨hok, hcv0, hcM⟩ := best_ok hvA hδ p ans'
  have hstack1 := stack_le_one vB hvA hδ 2
  have hδs0 : 0 < δ * p.s := mul_pos hδ hs
  -- per-round bound
  have hround : ∀ t ∈ Finset.range T,
      stackValue (kCutGame 2) vA vB - aliceUtil (kCutGame 2) vA (alg2 P vA) SB T t ≤
        (if t < E2 p then (1 : ℝ) else 0) + err + termB vB (alg2 P vA) SB T t / (δ * p.s) := by
    intro t _
    have htb := div_nonneg (termB_nonneg vB (alg2 P vA) SB T t) hδs0.le
    have hu0 : 0 ≤ aliceUtil (kCutGame 2) vA (alg2 P vA) SB T t := pv_nonneg_dens hvA hδ _ _
    by_cases ht : t < E2 p
    · rw [if_pos ht]; linarith
    · rw [if_neg ht]
      have hact : aliceAct (kCutGame 2) (alg2 P vA) SB T t = candCut p ans' c.1 c.2 := by
        rw [alg2_act, if_neg ht]; rfl
      by_cases hdev : bobBin (kCutGame 2) (alg2 P vA) SB T t = candBin c.2
      · -- Bob deviates: he pays at least `δ s`
        have hm := cand_margin hvB hδ p ans' c hM hcM hok τ (hinv c.1 hcM) hs hδs hτ
        have hterm : δ * p.s ≤ termB vB (alg2 P vA) SB T t := by
          unfold termB bobUtil
          rw [hdev, hact]
          change δ * p.s ≤ max (pieceValue vB (altPiece (candCut p ans' c.1 c.2).1 0))
            (pieceValue vB (altPiece (candCut p ans' c.1 c.2).1 1)) -
            pieceValue vB (altPiece (candCut p ans' c.1 c.2).1 (candBin c.2))
          have : pieceValue vB (altPiece (candCut p ans' c.1 c.2).1 (candBin c.2).rev) ≤
              max (pieceValue vB (altPiece (candCut p ans' c.1 c.2).1 0))
                (pieceValue vB (altPiece (candCut p ans' c.1 c.2).1 1)) := by
            generalize (candBin c.2).rev = r
            fin_cases r
            · exact le_max_left _ _
            · exact le_max_right _ _
          linarith
        have : 1 ≤ termB vB (alg2 P vA) SB T t / (δ * p.s) := by
          rw [le_div_iff₀ hδs0]; linarith
        linarith
      · -- Bob takes his intended bin: Alice gets the candidate value
        have hrev : (bobBin (kCutGame 2) (alg2 P vA) SB T t).rev = candBin c.2 := by
          generalize bobBin (kCutGame 2) (alg2 P vA) SB T t = b at hdev
          generalize candBin c.2 = d at hdev
          fin_cases b <;> fin_cases d <;> simp_all
        have hu : aliceUtil (kCutGame 2) vA (alg2 P vA) SB T t = candVal p vA ans' c := by
          rw [candVal_of_ok p ans' c hok]
          unfold aliceUtil
          rw [hrev, hact]; rfl
        rw [hu]
        linarith
  unfold regA
  calc ∑ t ∈ Finset.range T, (stackValue (kCutGame 2) vA vB - aliceUtil (kCutGame 2) vA (alg2 P vA) SB T t)
      ≤ ∑ t ∈ Finset.range T, ((if t < E2 p then (1 : ℝ) else 0) + err +
          termB vB (alg2 P vA) SB T t / (δ * p.s)) := Finset.sum_le_sum hround
    _ = (∑ t ∈ Finset.range T, (if t < E2 p then (1 : ℝ) else 0)) + T * err +
          (∑ t ∈ Finset.range T, termB vB (alg2 P vA) SB T t) / (δ * p.s) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          Finset.sum_div, nsmul_eq_mul]
    _ ≤ (E2 p : ℝ) + T * err + B / (δ * p.s) := by
        have h1 : (∑ t ∈ Finset.range T, (if t < E2 p then (1 : ℝ) else 0)) = E2 p := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            mul_one]
          have : (Finset.range T).filter (fun t => t < E2 p) = Finset.range (E2 p) := by
            ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [this, Finset.card_range]
        rw [h1, ← regB_eq]

end Reg

end Aux

end DuelingMultiPieces

namespace DuelingMultiPieces

open MeasureTheory Set

namespace Aux

lemma regB_myopic {G : CakeGame} (vB : ℝ → ℝ) (SA : AliceStrategy G) (SB : BobStrategy G)
    (hSB : IsMyopic G vB SB) (T : ℕ) : regB G vB SA SB T = 0 := by
  rw [regB_eq]
  apply Finset.sum_eq_zero
  intro t _
  have h := hSB T (history G SA SB T t) (aliceAct G SA SB T t)
  unfold termB bobUtil bobBin
  revert h
  generalize SB T (history G SA SB T t) (aliceAct G SA SB T t) = b
  intro h
  fin_cases b
  · have h' : pieceValue vB (G.pieces (aliceAct G SA SB T t) 1) ≤
        pieceValue vB (G.pieces (aliceAct G SA SB T t) 0) := h
    show max _ _ - pieceValue vB (G.pieces (aliceAct G SA SB T t) 0) = 0
    rw [max_eq_left h']; ring
  · have h' : pieceValue vB (G.pieces (aliceAct G SA SB T t) 0) ≤
        pieceValue vB (G.pieces (aliceAct G SA SB T t) 1) := h
    show max _ _ - pieceValue vB (G.pieces (aliceAct G SA SB T t) 1) = 0
    rw [max_eq_right h']; ring

/-- Parameters for the myopic case. -/
noncomputable def P1 (T : ℕ) : P2 :=
  ⟨⌈Real.sqrt T⌉₊, Nat.log 2 T + 1, 1, 1 / ((T : ℝ) + 1)⟩

lemma log_two_gt_half : (1 : ℝ) / 2 < Real.log 2 := by
  have := Real.log_two_gt_d9; linarith

lemma natLog_le (T : ℕ) (hT : 1 ≤ T) : (Nat.log 2 T : ℝ) ≤ 2 * Real.log T := by
  have h := Real.natLog_le_logb T 2
  have hl := log_two_gt_half
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by exact_mod_cast hT)
  rw [Real.logb] at h
  push_cast at h
  calc (Nat.log 2 T : ℝ) ≤ Real.log T / Real.log 2 := h
    _ ≤ 2 * Real.log T := by
      rw [div_le_iff₀ (by linarith)]; nlinarith

theorem proposition_1' (δ Δ : ℝ) (hδ : 0 < δ) (hδΔ : δ ≤ Δ) :
    ∃ SA : (ℝ → ℝ) → AliceStrategy (kCutGame 2), ∃ C : ℝ, ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      ∀ vA vB : ℝ → ℝ, IsDensity δ Δ vA → IsDensity δ Δ vB →
        ∀ SB : BobStrategy (kCutGame 2), IsMyopic (kCutGame 2) vB SB →
          regA (kCutGame 2) vA vB (SA vA) SB T ≤ C * Real.sqrt (T : ℝ) * Real.log (T : ℝ) := by
  refine ⟨fun vA => alg2 P1 vA, 9 + 6 * Δ, 36 ^ 4, ?_⟩
  intro T hT vA vB hvA hvB SB hSB
  have hB := regB_myopic vB (alg2 P1 vA) SB hSB T
  have hΔ := Delta_pos hvA hδ
  have hδ1 := dens_delta_le_one hvA
  have hTr : (36 : ℝ) ^ 4 ≤ T := by exact_mod_cast hT
  have hT1 : (1 : ℝ) ≤ T := le_trans (by norm_num) hTr
  set x := Real.sqrt T with hx
  set y := Real.sqrt x with hy
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hxx : x ^ 2 = T := Real.sq_sqrt (by linarith)
  have hyy : y ^ 2 = x := Real.sq_sqrt hx0
  have hy36 : 36 ≤ y := by
    rw [hy, Real.le_sqrt (by norm_num) hx0, hx, Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have hx1 : 1 ≤ x := by nlinarith
  set ℓ := Real.log T with hℓ
  have hℓy : ℓ ≤ 4 * y := by
    have : ℓ = 4 * Real.log y := by
      rw [hℓ, ← hxx, ← hyy, ← pow_mul, Real.log_pow]; norm_num
    rw [this]
    have := Real.log_le_sub_one_of_pos (show 0 < y by linarith)
    linarith
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith [Real.exp_one_lt_d9]
  -- parameters
  have hM : 1 ≤ (P1 T).M := by
    show 1 ≤ ⌈x⌉₊
    exact Nat.one_le_iff_ne_zero.2 (by
      intro h; rw [Nat.ceil_eq_zero] at h; linarith)
  have hMx : x ≤ ((P1 T).M : ℝ) := Nat.le_ceil x
  have hMx' : ((P1 T).M : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx0).le
  have hL : ((P1 T).L : ℝ) ≤ 3 * ℓ := by
    show ((Nat.log 2 T + 1 : ℕ) : ℝ) ≤ 3 * ℓ
    push_cast
    have := natLog_le T (by exact_mod_cast hT1)
    linarith
  have hL2 : (T : ℝ) < 2 ^ (P1 T).L := by
    show (T : ℝ) < 2 ^ (Nat.log 2 T + 1)
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) T
  have hR : (P1 T).R = 1 := rfl
  have hs : (P1 T).s = 1 / ((T : ℝ) + 1) := rfl
  have hEr : (E2 (P1 T) : ℝ) ≤ 9 * x * ℓ := by
    unfold E2; rw [hR]; push_cast
    have hL0 : (0 : ℝ) ≤ (P1 T).L := by positivity
    calc (((P1 T).M : ℝ) + 1) * (P1 T).L * 1 ≤ (x + 2) * (3 * ℓ) := by
          rw [mul_one]; apply mul_le_mul (by linarith) hL hL0 (by linarith)
      _ ≤ 9 * x * ℓ := by nlinarith
  have hE : E2 (P1 T) ≤ T := by
    have : 9 * x * ℓ ≤ T := by
      rw [← hxx, ← hyy]
      have a1 : 9 * y ^ 2 * ℓ ≤ 9 * y ^ 2 * (4 * y) :=
        mul_le_mul_of_nonneg_left hℓy (by positivity)
      have a2 : 0 ≤ y ^ 3 * (y - 36) := mul_nonneg (by positivity) (by linarith)
      nlinarith
    exact_mod_cast hEr.trans this
  have hs0 : 0 < (P1 T).s := by rw [hs]; positivity
  have hs1 : (P1 T).s ≤ 1 := by
    rw [hs, div_le_one (by linarith)]; linarith
  have hreg := alg2_regret hvA hvB hδ P1 SB T (by rw [hR]) hM hE hs0
    (by nlinarith) (by rw [hB]; simp; positivity)
  rw [hB] at hreg
  simp only [zero_div, add_zero] at hreg
  -- the error terms
  have hMr : (0 : ℝ) < (P1 T).M := by exact_mod_cast hM
  have t1 : (T : ℝ) * (1 / (P1 T).M) ≤ x := by
    rw [← hxx, mul_one_div, div_le_iff₀ hMr]; nlinarith
  have t2 : (T : ℝ) * (1 / 2 ^ (P1 T).L) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]; exact hL2.le
  have t3 : (T : ℝ) * (P1 T).s ≤ 1 := by
    rw [hs, mul_one_div, div_le_one (by linarith)]; linarith
  have hsplit : (T : ℝ) * (2 * Δ * (1 / (P1 T).M + 1 / 2 ^ (P1 T).L + (P1 T).s)) =
      2 * Δ * ((T : ℝ) * (1 / (P1 T).M) + (T : ℝ) * (1 / 2 ^ (P1 T).L) + (T : ℝ) * (P1 T).s) := by
    ring
  rw [hsplit] at hreg
  have : 2 * Δ * ((T : ℝ) * (1 / (P1 T).M) + (T : ℝ) * (1 / 2 ^ (P1 T).L) + (T : ℝ) * (P1 T).s)
      ≤ 6 * Δ * x * ℓ := by
    have : (T : ℝ) * (1 / (P1 T).M) + (T : ℝ) * (1 / 2 ^ (P1 T).L) + (T : ℝ) * (P1 T).s ≤ 3 * x * ℓ := by
      nlinarith
    nlinarith
  have hfinal : (9 + 6 * Δ) * x * ℓ = 9 * x * ℓ + 6 * Δ * x * ℓ := by ring
  rw [hfinal]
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

/-- Parameters for Proposition 4 (`ℓ = log T`, `a = (1-α)/3`, `r = (1+2α)/3`):
`M = ⌈T^a/ℓ^a⌉`, `L = ⌊log₂ T⌋ + 1`, `R = ⌈T^r/ℓ^{α/3}⌉`, `s = ℓ^{2/3}/T^a`. -/
noncomputable def P4 (α : ℝ) (T : ℕ) : P2 :=
  ⟨⌈(T : ℝ) ^ ((1 - α) / 3) / Real.log T ^ ((1 - α) / 3)⌉₊, Nat.log 2 T + 1,
    ⌈(T : ℝ) ^ ((1 + 2 * α) / 3) / Real.log T ^ (α / 3)⌉₊,
    Real.log T ^ ((2 : ℝ) / 3) / (T : ℝ) ^ ((1 - α) / 3)⟩

theorem proposition_4' (δ Δ : ℝ) (hδ : 0 < δ) (hδΔ : δ ≤ Δ) (α : ℝ) (hα : α ∈ Ioo (-1 / 2 : ℝ) 1) :
    ∃ SA : (ℝ → ℝ) → AliceStrategy (kCutGame 2), ∃ C : ℝ, ∀ c : ℝ, 0 < c → ∃ T₀ : ℕ,
      ∀ T : ℕ, T₀ ≤ T → ∀ vA vB : ℝ → ℝ, IsDensity δ Δ vA → IsDensity δ Δ vB →
        ∀ SB : BobStrategy (kCutGame 2),
          regB (kCutGame 2) vB (SA vA) SB T ≤ c * (T : ℝ) ^ α →
            regA (kCutGame 2) vA vB (SA vA) SB T ≤
              C * (T : ℝ) ^ ((2 + α) / 3) * Real.log (T : ℝ) ^ ((2 : ℝ) / 3) := by
  obtain ⟨hα1, hα2⟩ := hα
  refine ⟨fun vA => alg2 (P4 α) vA, 19 + 8 * Δ, ?_⟩
  intro c hc
  have ha : 0 < (1 - α) / 3 := by linarith
  have hr : 0 < (1 + 2 * α) / 3 := by linarith
  have hu : 0 < (2 - α) / 3 := by linarith
  have hev := (ev_log_ge 1).and ((ev_logpow 18 (2 / 3) ((1 - α) / 3) ha).and
    ((ev_logpow_ge (2 * c / δ) ((2 - α) / 3) hu).and ((ev_pow_ge (c / δ) ((1 - α) / 3) ha).and
      ((ev_logpow 1 (α / 3) ((1 + 2 * α) / 3) hr).and (eventually_ge_atTop 1)))))
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 hev
  refine ⟨T₀, ?_⟩
  intro T hT vA vB hvA hvB SB hBc
  obtain ⟨hℓ1, e2, e3, e4, e5, hT1⟩ := hT₀ T hT
  set ℓ := Real.log T with hℓdef
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  have hT0 : (0 : ℝ) < T := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hΔ := Delta_pos hvA hδ
  have hδ1 := dens_delta_le_one hvA
  -- atoms
  set A := (T : ℝ) ^ ((1 - α) / 3) with hA
  set Rr := (T : ℝ) ^ ((1 + 2 * α) / 3) with hRr
  set Tβ := (T : ℝ) ^ ((2 + α) / 3) with hTβ
  set Tα := (T : ℝ) ^ α with hTα
  set p := ℓ ^ ((2 : ℝ) / 3) with hp
  set q := ℓ ^ (α / 3) with hq
  set u := ℓ ^ ((2 - α) / 3) with hu'
  set w := ℓ ^ ((1 - α) / 3) with hw
  rw [one_mul] at e5
  have hA0 : 0 < A := Real.rpow_pos_of_pos hT0 _
  have hRr0 : 0 < Rr := Real.rpow_pos_of_pos hT0 _
  have hTβ0 : 0 < Tβ := Real.rpow_pos_of_pos hT0 _
  have hTα0 : 0 < Tα := Real.rpow_pos_of_pos hT0 _
  have hp0 : 0 < p := Real.rpow_pos_of_pos hℓ0 _
  have hq0 : 0 < q := Real.rpow_pos_of_pos hℓ0 _
  have hu0 : 0 < u := Real.rpow_pos_of_pos hℓ0 _
  have hw0 : 0 < w := Real.rpow_pos_of_pos hℓ0 _
  have i1 : (T : ℝ) = Tβ * A := by
    rw [hTβ, hA, ← Real.rpow_add hT0]; ring_nf; simp
  have i2 : Tβ = A * Rr := by
    rw [hTβ, hA, hRr, ← Real.rpow_add hT0]; ring_nf
  have i3 : Tα * A = Rr := by
    rw [hTα, hA, hRr, ← Real.rpow_add hT0]; ring_nf
  have i4 : q * u = p := by
    rw [hq, hu', hp, ← Real.rpow_add hℓ0]; ring_nf
  have i5 : q * w * p = ℓ := by
    rw [hq, hw, hp, ← Real.rpow_add hℓ0, ← Real.rpow_add hℓ0]; ring_nf; simp
  have i6 : w ≤ p := Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith)
  have hp1 : 1 ≤ p := Real.one_le_rpow hℓ1 (by norm_num)
  have hTβ1 : 1 ≤ Tβ := Real.one_le_rpow hTr (by linarith)
  have hpA : p ≤ A := by linarith
  have hAw : 1 ≤ A / w := by rw [le_div_iff₀ hw0]; linarith
  have hRq : 1 ≤ Rr / q := by rw [le_div_iff₀ hq0]; linarith
  set X := Tβ * p with hX
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le hTβ1 hp1
  set B := regB (kCutGame 2) vB (alg2 (P4 α) vA) SB T with hBdef
  have hB0 : 0 ≤ B := regB_nonneg _ _ _ _
  -- parameters
  have hMdef : ((P4 α T).M : ℝ) = ⌈A / w⌉₊ := rfl
  have hRdef : ((P4 α T).R : ℝ) = ⌈Rr / q⌉₊ := rfl
  have hs : (P4 α T).s = p / A := rfl
  have hM1 : A / w ≤ ((P4 α T).M : ℝ) := by rw [hMdef]; exact Nat.le_ceil _
  have hM2 : ((P4 α T).M : ℝ) ≤ 2 * (A / w) := by
    rw [hMdef]; have := Nat.ceil_lt_add_one (show 0 ≤ A / w by positivity); linarith
  have hR1 : Rr / q ≤ ((P4 α T).R : ℝ) := by rw [hRdef]; exact Nat.le_ceil _
  have hR2 : ((P4 α T).R : ℝ) ≤ 2 * (Rr / q) := by
    rw [hRdef]; have := Nat.ceil_lt_add_one (show 0 ≤ Rr / q by positivity); linarith
  have hM : 1 ≤ (P4 α T).M := by exact_mod_cast hAw.trans hM1
  have hR : 1 ≤ (P4 α T).R := by exact_mod_cast hRq.trans hR1
  have hMr : (0 : ℝ) < (P4 α T).M := by exact_mod_cast hM
  have hRr' : (0 : ℝ) < (P4 α T).R := by exact_mod_cast hR
  have hL : ((P4 α T).L : ℝ) ≤ 3 * ℓ := by
    show ((Nat.log 2 T + 1 : ℕ) : ℝ) ≤ 3 * ℓ
    push_cast
    have := natLog_le T hT1
    linarith
  have hL2 : (T : ℝ) < 2 ^ (P4 α T).L := by
    show (T : ℝ) < 2 ^ (Nat.log 2 T + 1)
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) T
  have hs0 : 0 < (P4 α T).s := by rw [hs]; positivity
  have hδs : δ * (P4 α T).s ≤ 1 := by
    rw [hs]
    have : p / A ≤ 1 := (div_le_one hA0).2 hpA
    exact mul_le_one₀ hδ1 (by positivity) this
  set b := c * Tα with hbdef
  have hb0 : 0 ≤ b := hB0.trans hBc
  -- `B / R ≤ c q / A`
  have hτb : B / (P4 α T).R ≤ c * q / A := by
    rw [div_le_div_iff₀ hRr' hA0]
    have h1 : B * A ≤ b * A := mul_le_mul_of_nonneg_right hBc hA0.le
    have h2 : b * A = c * Rr := by rw [hbdef, mul_assoc, i3]
    have h3 : c * Rr = c * q * (Rr / q) := by field_simp
    have h4 : c * q * (Rr / q) ≤ c * q * (P4 α T).R :=
      mul_le_mul_of_nonneg_left hR1 (by positivity)
    linarith
  have hcq : c * q ≤ δ * p / 2 := by
    rw [← i4]
    have : 2 * c / δ * q ≤ u * q := mul_le_mul_of_nonneg_right e3 hq0.le
    have e : 2 * c / δ * q = 2 * (c * q) / δ := by ring
    rw [e, div_le_iff₀ hδ] at this
    have : u * q * δ = δ * (q * u) := by ring
    linarith
  have hτ : B / (P4 α T).R ≤ δ * (P4 α T).s / 2 := by
    refine hτb.trans ?_
    rw [hs]
    have : δ * (p / A) / 2 = (δ * p / 2) / A := by ring
    rw [this]
    exact div_le_div_of_nonneg_right hcq hA0.le
  -- exploration length
  have hEr : (E2 (P4 α T) : ℝ) ≤ 18 * X := by
    unfold E2; push_cast
    have hL0 : (0 : ℝ) ≤ (P4 α T).L := by positivity
    have hM3 : ((P4 α T).M : ℝ) + 1 ≤ 3 * (A / w) := by linarith
    calc (((P4 α T).M : ℝ) + 1) * (P4 α T).L * (P4 α T).R
        ≤ (3 * (A / w)) * (3 * ℓ) * (2 * (Rr / q)) := by
          apply mul_le_mul (mul_le_mul hM3 hL hL0 (by positivity)) hR2 hRr'.le (by positivity)
      _ = 18 * (A * Rr) * (ℓ / (q * w)) := by field_simp; norm_num
      _ = 18 * X := by
          rw [← i2, ← i5, hX]; field_simp
  have hE : E2 (P4 α T) ≤ T := by
    have : 18 * X ≤ T := by
      rw [i1, hX]
      have : Tβ * (18 * p) ≤ Tβ * A := mul_le_mul_of_nonneg_left e2 hTβ0.le
      linarith
    exact_mod_cast hEr.trans this
  have hreg := alg2_regret hvA hvB hδ (P4 α) SB T hR hM hE hs0 hδs hτ
  rw [← hBdef] at hreg
  -- error terms
  have t1 : (T : ℝ) * (1 / (P4 α T).M) ≤ X := by
    rw [mul_one_div, div_le_iff₀ hMr]
    have : X * (A / w) ≤ X * (P4 α T).M := mul_le_mul_of_nonneg_left hM1 (by positivity)
    have e : X * (A / w) = Tβ * A * (p / w) := by rw [hX]; ring
    have hpw : 1 ≤ p / w := by rw [le_div_iff₀ hw0]; linarith
    have : Tβ * A ≤ Tβ * A * (p / w) := le_mul_of_one_le_right (by positivity) hpw
    rw [i1]; linarith
  have t2 : (T : ℝ) * (B / (P4 α T).R / δ) ≤ X := by
    have h1 : (T : ℝ) * (B / (P4 α T).R / δ) ≤ T * (c * q / A / δ) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hτb hδ.le) hT0.le
    have e : (T : ℝ) * (c * q / A / δ) = Tβ * (c * q / δ) := by rw [i1]; field_simp
    have h2 : c * q / δ ≤ p := by
      rw [div_le_iff₀ hδ]; have := mul_pos hδ hp0; linarith
    have h3 : Tβ * (c * q / δ) ≤ Tβ * p := mul_le_mul_of_nonneg_left h2 hTβ0.le
    rw [hX]; linarith
  have t3 : (T : ℝ) * (1 / 2 ^ (P4 α T).L) ≤ X := by
    rw [mul_one_div]
    have : (T : ℝ) / 2 ^ (P4 α T).L ≤ 1 := (div_le_one (by positivity)).2 hL2.le
    linarith
  have t4 : (T : ℝ) * (P4 α T).s = X := by
    rw [hs, i1, hX]; field_simp
  have t5 : B / (δ * (P4 α T).s) ≤ X := by
    rw [hs]
    have e : B / (δ * (p / A)) = B * A / (δ * p) := by field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have h1 : B * A ≤ c * Rr := by
      have := mul_le_mul_of_nonneg_right hBc hA0.le
      rw [hbdef, mul_assoc, i3] at this; exact this
    have h2 : c * Rr ≤ δ * A * Rr := by
      have : c ≤ δ * A := by rw [div_le_iff₀ hδ] at e4; linarith
      exact mul_le_mul_of_nonneg_right this hRr0.le
    have h3 : δ * A * Rr = δ * Tβ := by rw [i2]; ring
    have h4 : δ * Tβ ≤ X * (δ * p) := by
      rw [hX]
      have : δ * Tβ * 1 ≤ δ * Tβ * (p * p) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact one_le_mul_of_one_le_of_one_le hp1 hp1
      have e : Tβ * p * (δ * p) = δ * Tβ * (p * p) := by ring
      linarith
    linarith
  have hsplit : (T : ℝ) * (2 * Δ * (1 / (P4 α T).M + B / (P4 α T).R / δ + 1 / 2 ^ (P4 α T).L +
      (P4 α T).s)) = 2 * Δ * ((T : ℝ) * (1 / (P4 α T).M) + (T : ℝ) * (B / (P4 α T).R / δ) +
        (T : ℝ) * (1 / 2 ^ (P4 α T).L) + (T : ℝ) * (P4 α T).s) := by ring
  rw [hsplit] at hreg
  have hsum : 2 * Δ * ((T : ℝ) * (1 / (P4 α T).M) + (T : ℝ) * (B / (P4 α T).R / δ) +
      (T : ℝ) * (1 / 2 ^ (P4 α T).L) + (T : ℝ) * (P4 α T).s) ≤ 2 * Δ * (4 * X) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
  have hfin : (19 + 8 * Δ) * Tβ * p = 18 * X + 2 * Δ * (4 * X) + X := by rw [hX]; ring
  rw [hfin]
  linarith

end Aux

end DuelingMultiPieces

open DuelingMultiPieces MeasureTheory Set in
theorem solution (δ Δ : ℝ) (hδ : 0 < δ) (hδΔ : δ ≤ Δ) (α : ℝ) (hα : α ∈ Ioo (-1 / 2 : ℝ) 1) :
    ∃ SA : (ℝ → ℝ) → AliceStrategy (kCutGame 2), ∃ C : ℝ, ∀ c : ℝ, 0 < c → ∃ T₀ : ℕ,
      ∀ T : ℕ, T₀ ≤ T → ∀ vA vB : ℝ → ℝ, IsDensity δ Δ vA → IsDensity δ Δ vB →
        ∀ SB : BobStrategy (kCutGame 2),
          regB (kCutGame 2) vB (SA vA) SB T ≤ c * (T : ℝ) ^ α →
            regA (kCutGame 2) vA vB (SA vA) SB T ≤
              C * (T : ℝ) ^ ((2 + α) / 3) * Real.log (T : ℝ) ^ ((2 : ℝ) / 3) :=
  DuelingMultiPieces.Aux.proposition_4' δ Δ hδ hδΔ α hα
