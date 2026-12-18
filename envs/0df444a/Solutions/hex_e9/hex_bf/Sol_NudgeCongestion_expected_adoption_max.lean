-- Prove2me | solution 1 for NudgeCongestion.expected_adoption_max
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:17:08.409578+00:00
-- url     : https://prove2.me/submissions/4e3fb705-f68b-4bb1-bfd8-6a279c00c86b

import Mathlib
import Definitions.hex_c1.hex_91.Def_NudgeCongestion_CNA
import Definitions.hex_be.hex_c3.Def_NudgeCongestion_Cov
import Theorems.hex_e7.hex_2c.Thm_NudgeCongestion_theorem_B_1

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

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


namespace NudgeCongestion
namespace EAAux
open Finset

variable {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S] [DecidableEq J]

theorem numNudges_le_maxEligible (Z X : Finset (S × J)) (h : X ⊆ Z) (i : S) :
    numNudges X i ≤ maxEligible Z := by
  unfold numNudges maxEligible
  exact (Finset.card_le_card (Finset.filter_subset_filter _ h)).trans
    (Finset.le_sup (f := fun i : S => (Z.filter (fun p => p.1 = i)).card) (Finset.mem_univ i))

end EAAux
end NudgeCongestion

open NudgeCongestion NudgeCongestion.UtilAux NudgeCongestion.B1Aux NudgeCongestion.EAAux Finset in
theorem solution {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S]
    [DecidableEq J] (Z : Finset (S × J)) (C : J → ℕ) (u q : ℕ → ℝ) (Xs : Finset (S × J))
    (hq0 : q 0 = 0) (hqm : Monotone q) (hqc : DiscConcave q)
    (hu : IsCNAUtility u) (hopt : IsCNAOpt Z C u Xs) :
    (∀ X : Finset (S × J), IsFeasible Z C X →
      ∑ i : S, q (numNudges X i) =
          ∑ r ∈ Icc 1 (maxEligible Z), (q r - q (r - 1)) * (Cov r X : ℝ) ∧
      ∑ i : S, q (numNudges X i) =
          ∑ t ∈ Icc 1 (maxEligible Z),
            ((q t - q (t - 1)) -
              (if t + 1 ≤ maxEligible Z then q (t + 1) - q t else 0)) *
            ∑ r ∈ Icc 1 t, (Cov r X : ℝ)) ∧
    ∀ X : Finset (S × J), IsFeasible Z C X →
      ∑ i : S, q (numNudges X i) ≤ ∑ i : S, q (numNudges Xs i) := by
  set K := maxEligible Z
  refine ⟨fun X hX => ?_, fun X hX => ?_⟩
  · have h1 : ∑ i : S, q (numNudges X i) =
        ∑ r ∈ Icc 1 K, (q r - q (r - 1)) * (Cov r X : ℝ) := by
      rw [repr_sum q X K (numNudges_le_maxEligible Z X hX.1), hq0]; ring
    refine ⟨h1, ?_⟩
    rw [h1]
    let d : ℕ → ℝ := fun r => if r ≤ K then q r - q (r - 1) else 0
    have e1 : ∑ r ∈ Icc 1 K, (q r - q (r - 1)) * (Cov r X : ℝ) =
        ∑ r ∈ Icc 1 K, d r * (Cov r X : ℝ) :=
      Finset.sum_congr rfl fun r hr => by
        simp only [d, if_pos (Finset.mem_Icc.1 hr).2]
    rw [e1, abel d (fun r => (Cov r X : ℝ)) K]
    simp only [d, show ¬ (K + 1 ≤ K) from by omega, if_false, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [if_pos (Finset.mem_Icc.1 ht).2]
    simp only [Nat.add_sub_cancel]
  · have hpm : PrefixMaximal Z C Xs := (theorem_B_1 Z C u Xs hu hopt.1).1 hopt
    exact util_le_of_prefix q hqm hqc Xs X Z.card
      (numNudges_le_Zcard Z Xs hopt.1.1) (numNudges_le_Zcard Z X hX.1) (fun t ht => hpm X hX t ht)
