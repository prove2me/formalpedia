-- Prove2me | solution 1 for NudgeCongestion.theorem_B_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:16:18.055684+00:00
-- url     : https://prove2.me/submissions/7697afa1-e366-474f-839a-c00b0ca117e6

import Mathlib
import Definitions.hex_c1.hex_91.Def_NudgeCongestion_CNA
import Definitions.hex_be.hex_c3.Def_NudgeCongestion_Cov
import Theorems.hex_fc.hex_53.Thm_NudgeCongestion_level_augmentation

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace NudgeCongestion
namespace AugAux

open Finset

variable {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S] [DecidableEq J]

theorem numNudges_insert (X : Finset (S × J)) (p : S × J) (hp : p ∉ X) (i : S) :
    numNudges (insert p X) i = numNudges X i + if i = p.1 then 1 else 0 := by
  unfold numNudges
  by_cases h : i = p.1
  · subst h; rw [Finset.filter_insert, if_pos rfl, Finset.card_insert_of_notMem (by simp [hp]), if_pos rfl]
  · rw [Finset.filter_insert, if_neg (fun h' => h h'.symm), if_neg h]; simp

theorem load_insert (X : Finset (S × J)) (p : S × J) (hp : p ∉ X) (j : J) :
    load (insert p X) j = load X j + if j = p.2 then 1 else 0 := by
  unfold load
  by_cases h : j = p.2
  · subst h; rw [Finset.filter_insert, if_pos rfl, Finset.card_insert_of_notMem (by simp [hp]), if_pos rfl]
  · rw [Finset.filter_insert, if_neg (fun h' => h h'.symm), if_neg h]; simp

theorem numNudges_erase (X : Finset (S × J)) (q : S × J) (hq : q ∈ X) (i : S) :
    numNudges (X.erase q) i + (if i = q.1 then 1 else 0) = numNudges X i := by
  unfold numNudges; rw [Finset.filter_erase]
  split_ifs with h
  · have hm : q ∈ X.filter (fun p => p.1 = i) := Finset.mem_filter.2 ⟨hq, h.symm⟩
    rw [Finset.card_erase_of_mem hm]
    have := Finset.card_pos.2 ⟨q, hm⟩; omega
  · rw [Finset.erase_eq_of_notMem (by simp; intro _; exact fun h' => h h'.symm)]; simp

theorem load_erase (X : Finset (S × J)) (q : S × J) (hq : q ∈ X) (j : J) :
    load (X.erase q) j + (if j = q.2 then 1 else 0) = load X j := by
  unfold load; rw [Finset.filter_erase]
  split_ifs with h
  · have hm : q ∈ X.filter (fun p => p.2 = j) := Finset.mem_filter.2 ⟨hq, h.symm⟩
    rw [Finset.card_erase_of_mem hm]
    have := Finset.card_pos.2 ⟨q, hm⟩; omega
  · rw [Finset.erase_eq_of_notMem (by simp; intro _; exact fun h' => h h'.symm)]; simp

theorem card_eq_sum (X : Finset (S × J)) : X.card = ∑ i : S, numNudges X i := by
  unfold numNudges
  exact Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))

theorem load_le_cbar (Z X : Finset (S × J)) (h : X ⊆ Z) (j : J) : load X j ≤ cbar Z j := by
  unfold load cbar; exact Finset.card_le_card (Finset.filter_subset_filter _ h)

theorem numNudges_le_card (X : Finset (S × J)) (i : S) : numNudges X i ≤ X.card := by
  unfold numNudges; exact Finset.card_filter_le _ _

theorem sum_Cov_eq (X : Finset (S × J)) (t : ℕ) :
    ∑ r ∈ Icc 1 t, Cov r X = ∑ i : S, min (numNudges X i) t := by
  unfold Cov
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.card_filter]
  have : (Icc 1 t).filter (fun r => r ≤ numNudges X i) = Icc 1 (min (numNudges X i) t) := by
    ext r; simp; omega
  rw [this]; simp

theorem trim (Y : Finset (S × J)) (t : ℕ) :
    ∃ Y0 ⊆ Y, ∀ i, numNudges Y0 i = min (numNudges Y i) t := by
  have h : ∀ i : S, ∃ s ⊆ Y.filter (fun p => p.1 = i), s.card = min (numNudges Y i) t :=
    fun i => Finset.exists_subset_card_eq (min_le_left _ _)
  choose s hs hcard using h
  refine ⟨univ.biUnion s, fun p hp => ?_, fun i => ?_⟩
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 hp
    exact (Finset.mem_filter.1 (hs i hi)).1
  · rw [← hcard i]; unfold numNudges; congr 1
    ext p; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i', hi'⟩, rfl⟩
      have := (Finset.mem_filter.1 (hs i' hi')).2; rw [this]; exact hi'
    · intro hp; exact ⟨⟨i, hp⟩, (Finset.mem_filter.1 (hs i hp)).2⟩

theorem sum_add_ind (f : S → ℕ) (m : S) :
    ∑ i : S, (f i + if i = m then 1 else 0) = ∑ i : S, f i + 1 := by
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' univ m (fun _ => 1)]; simp

theorem feasible_of_subset (Z : Finset (S × J)) (C : J → ℕ) (X Y : Finset (S × J))
    (hX : IsFeasible Z C X) (h : Y ⊆ X) : IsFeasible Z C Y :=
  ⟨h.trans hX.1, fun j hj => le_trans
    (by unfold load; exact Finset.card_le_card (Finset.filter_subset_filter _ h)) (hX.2 j hj)⟩

end AugAux
end NudgeCongestion

namespace NudgeCongestion
namespace UtilAux

open Finset

variable {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S] [DecidableEq J]

theorem util_add (u : ℕ → ℝ) (X X' : Finset (S × J)) (i0 : S)
    (h : ∀ i, numNudges X' i = numNudges X i + if i = i0 then 1 else 0) :
    utility u X' = utility u X + (u (numNudges X i0 + 1) - u (numNudges X i0)) := by
  unfold utility
  have : ∑ i : S, u (numNudges X' i) - ∑ i : S, u (numNudges X i) =
      u (numNudges X i0 + 1) - u (numNudges X i0) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i0]
    · rw [h i0]; simp
    · intro i _ hi; rw [h i, if_neg hi]; simp
    · intro h'; exact absurd (Finset.mem_univ _) h'
  linarith

theorem util_swap (u : ℕ → ℝ) (X X' : Finset (S × J)) (i0 l : S) (hne : l ≠ i0)
    (h : ∀ i, numNudges X' i + (if i = l then 1 else 0) = numNudges X i + if i = i0 then 1 else 0) :
    utility u X' = utility u X + (u (numNudges X i0 + 1) - u (numNudges X i0)) -
      (u (numNudges X l) - u (numNudges X l - 1)) := by
  unfold utility
  have h0 : numNudges X' i0 = numNudges X i0 + 1 := by
    have := h i0; simp [Ne.symm hne] at this; omega
  have hl : numNudges X' l = numNudges X l - 1 := by
    have := h l; simp [hne] at this; omega
  have : ∑ i : S, u (numNudges X' i) - ∑ i : S, u (numNudges X i) =
      (u (numNudges X i0 + 1) - u (numNudges X i0)) +
        (u (numNudges X l - 1) - u (numNudges X l)) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_add i0 l (Ne.symm hne)]
    · rw [h0, hl]
    · intro i _ ⟨h1, h2⟩
      have := h i; simp [h1, h2] at this; rw [this]; simp
    · intro h'; exact absurd (Finset.mem_univ _) h'
    · intro h'; exact absurd (Finset.mem_univ _) h'
  linarith

theorem strict_incr_lt (u : ℕ → ℝ) (hu : StrictDiscConcave u) (a b : ℕ) (hab : a < b) :
    u (b + 1) - u b < u (a + 1) - u a := by
  induction b with
  | zero => omega
  | succ b ih =>
    have := hu b
    rcases Nat.lt_succ_iff_lt_or_eq.1 hab with h | h
    · have := ih h; linarith
    · subst h; linarith

theorem incr_le (u : ℕ → ℝ) (hu : DiscConcave u) (a b : ℕ) (hab : a ≤ b) :
    u (b + 1) - u b ≤ u (a + 1) - u a := by
  induction b with
  | zero => have : a = 0 := by omega
            subst this; exact le_refl _
  | succ b ih =>
    have := hu b
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hab) with h | h
    · have := ih (Nat.lt_succ_iff.1 h); linarith
    · rw [h]

theorem incr_nonneg (u : ℕ → ℝ) (hu : Monotone u) (a : ℕ) : 0 ≤ u (a + 1) - u a :=
  sub_nonneg.2 (hu (Nat.le_succ a))

/-- Summation by parts. -/
theorem abel (d c : ℕ → ℝ) (N : ℕ) :
    ∑ r ∈ Icc 1 N, d r * c r =
      ∑ t ∈ Icc 1 N, (d t - d (t + 1)) * ∑ r ∈ Icc 1 t, c r + d (N + 1) * ∑ r ∈ Icc 1 N, c r := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega)]
    ring

theorem telescope (f : ℕ → ℝ) (k : ℕ) : ∑ r ∈ Icc 1 k, (f r - f (r - 1)) = f k - f 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; simp

theorem repr_one (f : ℕ → ℝ) (k N : ℕ) (hk : k ≤ N) :
    f k = f 0 + ∑ r ∈ Icc 1 N, (f r - f (r - 1)) * (if r ≤ k then 1 else 0) := by
  have : ∑ r ∈ Icc 1 N, (f r - f (r - 1)) * (if r ≤ k then (1:ℝ) else 0) =
      ∑ r ∈ Icc 1 k, (f r - f (r - 1)) := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    congr 1; ext r; simp; omega
  rw [this, telescope]; ring

theorem Cov_real (r : ℕ) (X : Finset (S × J)) :
    (Cov r X : ℝ) = ∑ i : S, (if r ≤ numNudges X i then (1:ℝ) else 0) := by
  unfold Cov; rw [Finset.card_filter]; push_cast; rfl

theorem repr_sum (f : ℕ → ℝ) (X : Finset (S × J)) (N : ℕ) (hN : ∀ i, numNudges X i ≤ N) :
    ∑ i : S, f (numNudges X i) =
      Fintype.card S * f 0 + ∑ r ∈ Icc 1 N, (f r - f (r - 1)) * (Cov r X : ℝ) := by
  simp_rw [Cov_real, Finset.mul_sum]
  rw [Finset.sum_comm]
  have e : (Fintype.card S : ℝ) * f 0 = ∑ _i : S, f 0 := by simp
  rw [e, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => repr_one f _ N (hN i)

end UtilAux
end NudgeCongestion

namespace NudgeCongestion
namespace B1Aux
open Finset UtilAux

variable {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S] [DecidableEq J]

theorem numNudges_le_Zcard (Z X : Finset (S × J)) (h : X ⊆ Z) (i : S) :
    numNudges X i ≤ Z.card := by
  unfold numNudges
  exact (Finset.card_filter_le _ _).trans (Finset.card_le_card h)

theorem incr_pos (u : ℕ → ℝ) (hu : IsCNAUtility u) (a : ℕ) : 0 < u (a + 1) - u a := by
  have h1 := strict_incr_lt u hu.2.2 a (a + 1) (by omega)
  have h2 := incr_nonneg u hu.2.1 (a + 1)
  linarith

/-- Prefix sums of coverage dominate ⇒ utility dominates (for increasing, discretely concave
`f`). -/
theorem util_le_of_prefix (f : ℕ → ℝ) (hm : Monotone f) (hc : DiscConcave f)
    (X Y : Finset (S × J)) (N : ℕ) (hX : ∀ i, numNudges X i ≤ N) (hY : ∀ i, numNudges Y i ≤ N)
    (hP : ∀ t, 1 ≤ t → ∑ r ∈ Icc 1 t, Cov r Y ≤ ∑ r ∈ Icc 1 t, Cov r X) :
    ∑ i : S, f (numNudges Y i) ≤ ∑ i : S, f (numNudges X i) := by
  rw [repr_sum f X N hX, repr_sum f Y N hY]
  have hPr : ∀ t, 1 ≤ t → ∑ r ∈ Icc 1 t, (Cov r Y : ℝ) ≤ ∑ r ∈ Icc 1 t, (Cov r X : ℝ) := by
    intro t ht; exact_mod_cast hP t ht
  rw [abel (fun r => f r - f (r - 1)) (fun r => (Cov r X : ℝ)) N,
    abel (fun r => f r - f (r - 1)) (fun r => (Cov r Y : ℝ)) N]
  have hco : ∀ t ∈ Icc 1 N, 0 ≤ (f t - f (t - 1)) - (f (t + 1) - f (t + 1 - 1)) := by
    intro t ht
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by simp at ht; omega⟩
    have := incr_le f hc s (s + 1) (by omega)
    simp only [Nat.add_sub_cancel]; linarith
  have hlast : 0 ≤ f (N + 1) - f (N + 1 - 1) := by
    simp only [Nat.add_sub_cancel]; exact incr_nonneg f hm N
  have hsum : ∑ t ∈ Icc 1 N, ((f t - f (t - 1)) - (f (t + 1) - f (t + 1 - 1))) *
        ∑ r ∈ Icc 1 t, (Cov r Y : ℝ) ≤
      ∑ t ∈ Icc 1 N, ((f t - f (t - 1)) - (f (t + 1) - f (t + 1 - 1))) *
        ∑ r ∈ Icc 1 t, (Cov r X : ℝ) :=
    Finset.sum_le_sum fun t ht =>
      mul_le_mul_of_nonneg_left (hPr t (by simp at ht; omega)) (hco t ht)
  have hN : (f (N + 1) - f (N + 1 - 1)) * ∑ r ∈ Icc 1 N, (Cov r Y : ℝ) ≤
      (f (N + 1) - f (N + 1 - 1)) * ∑ r ∈ Icc 1 N, (Cov r X : ℝ) := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0; simp
    · exact mul_le_mul_of_nonneg_left (hPr N h0) hlast
  try simp only at hsum hN ⊢
  linarith

end B1Aux
end NudgeCongestion

open NudgeCongestion NudgeCongestion.UtilAux NudgeCongestion.B1Aux Finset in
theorem solution {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S] [DecidableEq J]
    (Z : Finset (S × J)) (C : J → ℕ) (u : ℕ → ℝ) (X : Finset (S × J))
    (hu : IsCNAUtility u) (hX : IsFeasible Z C X) :
    IsCNAOpt Z C u X ↔ PrefixMaximal Z C X := by
  constructor
  · intro hopt Y hY t _
    by_contra hlt
    push_neg at hlt
    obtain ⟨X', i0, hX'f, hi0, hcase⟩ := level_augmentation Z C X Y hX hY t hlt
    have hle := hopt.2 X' hX'f
    rcases hcase with ha | ⟨l, htl, hrel⟩
    · rw [util_add u X X' i0 ha] at hle
      have := incr_pos u hu (numNudges X i0); linarith
    · have hne : l ≠ i0 := by rintro rfl; omega
      rw [util_swap u X X' i0 l hne hrel] at hle
      have h1 := strict_incr_lt u hu.2.2 (numNudges X i0) (numNudges X l - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at h1
      linarith
  · intro hpm
    refine ⟨hX, fun Y hY => ?_⟩
    unfold utility
    exact util_le_of_prefix u hu.2.1 (fun t => le_of_lt (hu.2.2 t)) X Y Z.card
      (numNudges_le_Zcard Z X hX.1) (numNudges_le_Zcard Z Y hY.1) (fun t ht => hpm Y hY t ht)
