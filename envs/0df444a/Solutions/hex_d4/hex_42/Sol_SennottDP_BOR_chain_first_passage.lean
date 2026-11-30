-- Prove2me | solution 1 for SennottDP.BOR.chain_first_passage
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T08:41:17.728624+00:00
-- url     : https://prove2.me/submissions/d531eed1-47bb-4f47-b7e8-bbe15b046c99

import Mathlib
import Definitions.hex_1c.hex_42.Def_SennottDP_BOR_ChainMatrix
import Theorems.hex_be.hex_77.Thm_SennottDP_BOR_chain_bridges

open scoped ENNReal NNReal
open Filter Topology

namespace SennottDP.BOR

open Classical

section Aux
variable {S : Type} [Countable S] {Act : Type} {M : SennottDP.Discounted.MDC S Act}
lemma stateProb_eq_pw (d : RandStationaryPolicy M) (i : S) (t : ℕ) (j : S) :
    stateProb d.toPolicy i t j = pw (kerG d ∅) t i j := (chain_bridges M d).1 i t j

lemma firstPassHit_eq_fh (d : RandStationaryPolicy M) (i : S) (G : Set S) (t : ℕ) (j : S) :
    firstPassHit d.toPolicy i G t j = fh d G i t j := (chain_bridges M d).2.1 i G t j

lemma expCost_eq_mc (d : RandStationaryPolicy M) (i : S) (t : ℕ) :
    expCost d.toPolicy i t = ∑' j, pw (kerG d ∅) t i j * cst d j := (chain_bridges M d).2.2.1 i t

lemma passageCost_eq_mc (d : RandStationaryPolicy M) (i : S) (G : Set S) :
    passageCost d.toPolicy i G = ∑' t, ∑' j, pw (kerG d G) t i j * cst d j :=
  (chain_bridges M d).2.2.2 i G

lemma kerG_sum_one (d : RandStationaryPolicy M) (k : S) : ∑' j, kerG d ∅ k j = 1 := by
  simp only [kerG, Set.mem_empty_iff_false, if_false]
  rw [ENNReal.tsum_comm]
  calc ∑' a, ∑' j, d.dist k a * M.P k a j = ∑' a, d.dist k a * ∑' j, M.P k a j := by
        simp_rw [ENNReal.tsum_mul_left]
    _ = ∑ a ∈ M.A k, d.dist k a * ∑' j, M.P k a j := by
        rw [tsum_eq_sum]
        intro a ha; simp [d.dist_supp k a ha]
    _ = ∑ a ∈ M.A k, d.dist k a := by
        refine Finset.sum_congr rfl (fun a ha => ?_)
        rw [M.P_sum k a ha, mul_one]
    _ = 1 := d.dist_sum k

lemma kerG_eq (d : RandStationaryPolicy M) (G : Set S) (k j : S) :
    kerG d G k j = if j ∈ G then 0 else kerG d ∅ k j := by
  simp [kerG]

lemma pw_succ_apply (p : S → S → ℝ≥0∞) (n : ℕ) (i j : S) :
    pw p (n+1) i j = ∑' k, pw p n i k * p k j := rfl

lemma tsum_pw_zero (p : S → S → ℝ≥0∞) (i : S) (g : S → ℝ≥0∞) :
    ∑' j, pw p 0 i j * g j = g i := by
  rw [tsum_eq_single i]
  · simp [pw]
  · intro j hj; simp [pw, Ne.symm hj]

lemma fh_succ (d : RandStationaryPolicy M) (G : Set S) (i : S) (t : ℕ) (j : S) :
    fh d G i (t+1) j = if j ∈ G then ∑' k, pw (kerG d G) t i k * kerG d ∅ k j else 0 := rfl

lemma fh_zero (d : RandStationaryPolicy M) (G : Set S) (i j : S) : fh d G i 0 j = 0 := rfl

/-- One step: mass that survives `t` steps either enters `G` at `t+1` or survives `t+1` steps. -/
lemma step_split (d : RandStationaryPolicy M) (G : Set S) (i : S) (t : ℕ) (w : S → ℝ≥0∞) :
    ∑' k, pw (kerG d G) t i k * ∑' j, kerG d ∅ k j * w j =
      ∑' j, fh d G i (t+1) j * w j + ∑' j, pw (kerG d G) (t+1) i j * w j := by
  have e : ∀ k, pw (kerG d G) t i k * ∑' j, kerG d ∅ k j * w j =
      ∑' j, (if j ∈ G then pw (kerG d G) t i k * kerG d ∅ k j * w j else 0) +
      ∑' j, pw (kerG d G) t i k * kerG d G k j * w j := by
    intro k
    rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
    refine tsum_congr (fun j => ?_)
    rw [kerG_eq d G k j]
    by_cases hj : j ∈ G <;> simp [hj, mul_assoc]
  rw [tsum_congr e, ENNReal.tsum_add]
  congr 1
  · rw [ENNReal.tsum_comm]
    refine tsum_congr (fun j => ?_)
    rw [fh_succ]
    by_cases hj : j ∈ G
    · simp only [hj, if_true]
      rw [ENNReal.tsum_mul_right]
    · simp [hj]
  · rw [ENNReal.tsum_comm]
    refine tsum_congr (fun j => ?_)
    rw [pw_succ_apply, ENNReal.tsum_mul_right]

lemma sv_succ (d : RandStationaryPolicy M) (G : Set S) (i : S) (t : ℕ) :
    sv d G i t = ∑' j, fh d G i (t+1) j + sv d G i (t+1) := by
  have := step_split d G i t (fun _ => 1)
  simp only [mul_one, kerG_sum_one] at this
  exact this

lemma sv_zero (d : RandStationaryPolicy M) (G : Set S) (i : S) : sv d G i 0 = 1 := by
  simpa [sv] using tsum_pw_zero (kerG d G) i (fun _ => 1)

lemma sv_add_partial (d : RandStationaryPolicy M) (G : Set S) (i : S) :
    ∀ t, sv d G i t + ∑ s ∈ Finset.range (t+1), fp d G i s = 1 := by
  intro t
  induction t with
  | zero => simp [sv_zero, fp, fh_zero]
  | succ t ih =>
    rw [Finset.sum_range_succ, ← ih, sv_succ d G i t, fp]
    ring

lemma partial_fp_le_one (d : RandStationaryPolicy M) (G : Set S) (i : S) (t : ℕ) :
    ∑ s ∈ Finset.range t, fp d G i s ≤ 1 := by
  cases t with
  | zero => simp
  | succ t => rw [← sv_add_partial d G i t]; exact le_add_self

lemma mean_identity (d : RandStationaryPolicy M) (G : Set S) (i : S) :
    ∀ N : ℕ, ∑ t ∈ Finset.range (N + 1), (t : ℝ≥0∞) * fp d G i t + (N : ℝ≥0∞) * sv d G i N
      = ∑ k ∈ Finset.range N, sv d G i k := by
  intro N
  induction N with
  | zero => simp [fp, fh_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ (fun t : ℕ => (t : ℝ≥0∞) * fp d G i t) (N + 1),
      Finset.sum_range_succ (fun k => sv d G i k) N, ← ih, sv_succ d G i N, fp]
    push_cast
    ring

lemma ennsum_split (f : ℕ → ℝ≥0∞) (k : ℕ) :
    ∑' i, f i = ∑ i ∈ Finset.range k, f i + ∑' i, f (i + k) :=
  ((ENNReal.summable (f := fun n => f (n + k))).sum_add_tsum_nat_add').symm

/-! ### Bridges between history sums and matrix quantities -/

lemma firstPassProb_eq_fp (d : RandStationaryPolicy M) (i : S) (G : Set S) (t : ℕ) :
    firstPassProb d.toPolicy i G t = fp d G i t := by
  simp [firstPassProb, fp, firstPassHit_eq_fh]

lemma hitProb_eq (d : RandStationaryPolicy M) (i : S) (G : Set S) :
    hitProb d.toPolicy i G = ∑' t, fp d G i t := by
  simp [hitProb, firstPassProb_eq_fp]

/-- If `P(T > t)` is summable, the first passage is a.s. finite with mean `∑ P(T > t)`. -/
lemma hitProb_eq_one_of_sum_sv (d : RandStationaryPolicy M) (i : S) (G : Set S)
    (h : ∑' t, sv d G i t ≠ ⊤) : hitProb d.toPolicy i G = 1 := by
  have hlim : Tendsto (sv d G i) atTop (𝓝 0) := ENNReal.tendsto_atTop_zero_of_tsum_ne_top h
  have hpart : Tendsto (fun t => ∑ s ∈ Finset.range (t+1), fp d G i s) atTop
      (𝓝 (∑' t, fp d G i t)) :=
    (ENNReal.tendsto_nat_tsum (fp d G i)).comp (tendsto_add_atTop_nat 1)
  have hsum : Tendsto (fun t => sv d G i t + ∑ s ∈ Finset.range (t+1), fp d G i s) atTop
      (𝓝 (0 + ∑' t, fp d G i t)) := hlim.add hpart
  simp_rw [sv_add_partial] at hsum
  rw [hitProb_eq]
  have := tendsto_nhds_unique hsum tendsto_const_nhds
  simpa using this

lemma sv_eq_tail (d : RandStationaryPolicy M) (i : S) (G : Set S) (h1 : hitProb d.toPolicy i G = 1)
    (N : ℕ) : sv d G i N = ∑' t, fp d G i (t + (N+1)) := by
  rw [hitProb_eq] at h1
  have e1 := sv_add_partial d G i N
  have e2 : ∑' t, fp d G i t = ∑ s ∈ Finset.range (N+1), fp d G i s + ∑' t, fp d G i (t + (N+1)) :=
    ennsum_split _ (N+1)
  rw [h1] at e2
  have hfin : ∑ s ∈ Finset.range (N+1), fp d G i s ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (partial_fp_le_one d G i (N+1))
  have := e1.trans e2
  rw [add_comm (sv d G i N)] at this
  exact (ENNReal.add_right_inj hfin).1 this

lemma meanPassage_eq_sum_sv (d : RandStationaryPolicy M) (i : S) (G : Set S)
    (h1 : hitProb d.toPolicy i G = 1) : meanPassage d.toPolicy i G = ∑' t, sv d G i t := by
  rw [meanPassage, if_pos h1]
  simp_rw [firstPassProb_eq_fp]
  apply le_antisymm
  · refine ENNReal.tsum_le_of_sum_range_le (fun N => ?_)
    cases N with
    | zero => simp
    | succ N =>
      calc ∑ t ∈ Finset.range (N+1), (t : ℝ≥0∞) * fp d G i t
          ≤ ∑ t ∈ Finset.range (N + 1), (t : ℝ≥0∞) * fp d G i t + (N : ℝ≥0∞) * sv d G i N :=
            le_self_add
        _ = ∑ k ∈ Finset.range N, sv d G i k := mean_identity d G i N
        _ ≤ ∑' k, sv d G i k := ENNReal.sum_le_tsum _
  · refine ENNReal.tsum_le_of_sum_range_le (fun N => ?_)
    calc ∑ k ∈ Finset.range N, sv d G i k
        = ∑ t ∈ Finset.range (N + 1), (t : ℝ≥0∞) * fp d G i t + (N : ℝ≥0∞) * sv d G i N :=
          (mean_identity d G i N).symm
      _ ≤ ∑ t ∈ Finset.range (N + 1), (t : ℝ≥0∞) * fp d G i t +
            ∑' t, ((t + (N+1) : ℕ) : ℝ≥0∞) * fp d G i (t + (N+1)) := by
          gcongr
          rw [sv_eq_tail d i G h1 N, ← ENNReal.tsum_mul_left]
          refine ENNReal.tsum_le_tsum (fun t => ?_)
          gcongr
          exact_mod_cast (by omega : N ≤ t + (N+1))
      _ = ∑' t : ℕ, (t : ℝ≥0∞) * fp d G i t :=
          (ennsum_split (fun t : ℕ => (t : ℝ≥0∞) * fp d G i t) (N+1)).symm

lemma inR_of_sum_sv (d : RandStationaryPolicy M) (i : S) (G : Set S)
    (h : ∑' t, sv d G i t ≠ ⊤) : InR d.toPolicy i G := by
  have h1 := hitProb_eq_one_of_sum_sv d i G h
  exact ⟨h1, by rw [meanPassage_eq_sum_sv d i G h1]; exact lt_top_iff_ne_top.2 h⟩

end Aux

end SennottDP.BOR

open SennottDP.BOR in
theorem solution {S Act : Type} [Countable S] (M : SennottDP.Discounted.MDC S Act)
    (d : RandStationaryPolicy M) :
    (∀ i G, hitProb d.toPolicy i G = ∑' t, fp d G i t) ∧
    (∀ i G, ∑' t, sv d G i t ≠ ⊤ → InR d.toPolicy i G) ∧
    (∀ i G, InR d.toPolicy i G → meanPassage d.toPolicy i G = ∑' t, sv d G i t) :=
  ⟨fun i G => hitProb_eq d i G, fun i G h => inR_of_sum_sv d i G h,
   fun i G h => meanPassage_eq_sum_sv d i G h.1⟩
