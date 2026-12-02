-- Prove2me | solution 1 for SeqPostedPricing.PartitionSPM.theorem_22_prefix_claim
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:17:56.537563+00:00
-- url     : https://prove2.me/submissions/bcacaf59-9971-46bd-ba8d-4300aad61371

import Mathlib
import Definitions.hex_0e.hex_68.Def_SeqPostedPricing_PartitionSPM_kOfferProb
set_option autoImplicit false

open scoped BigOperators
namespace R5Comb1654Prefix
variable {α : Type*} [DecidableEq α]

private def weight (q : α → ℝ) (s A : Finset α) : ℝ :=
  (∏ i ∈ A, q i) * ∏ i ∈ s \ A, (1 - q i)

private def average (q : α → ℝ) (s : Finset α) (f : ℕ → ℝ) : ℝ :=
  ∑ A ∈ s.powerset, weight q s A * f A.card

private def cut (q : α → ℝ) (k : ℕ) (s : Finset α) : ℝ :=
  ∑ A ∈ s.powerset.filter (fun A => A.card < k), weight q s A

private lemma weight_insert_absent (q : α → ℝ) (s A : Finset α) (a : α)
    (ha : a ∉ s) (hA : A ⊆ s) :
    weight q (insert a s) A = (1 - q a) * weight q s A := by
  have hn : a ∉ A := fun h => ha (hA h)
  rw [weight, Finset.insert_sdiff_of_notMem s hn, Finset.prod_insert]
  · unfold weight
    ring
  · simp [ha]

private lemma weight_insert_present (q : α → ℝ) (s A : Finset α) (a : α)
    (ha : a ∉ s) (hA : A ⊆ s) :
    weight q (insert a s) (insert a A) = q a * weight q s A := by
  have hn : a ∉ A := fun h => ha (hA h)
  have hd : insert a s \ insert a A = s \ A := by
    ext b
    by_cases hb : b = a
    · subst b; simp [ha]
    · simp [hb]
  unfold weight
  rw [hd, Finset.prod_insert hn]
  ring

private lemma average_insert (q : α → ℝ) (s : Finset α) (a : α)
    (ha : a ∉ s) (f : ℕ → ℝ) :
    average q (insert a s) f = (1 - q a) * average q s f +
      q a * average q s (fun m => f (m + 1)) := by
  unfold average
  rw [Finset.sum_powerset_insert ha]
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro A hA
    rw [weight_insert_absent q s A a ha (Finset.mem_powerset.mp hA)]
    ring
  · apply Finset.sum_congr rfl
    intro A hA
    have hn : a ∉ A := fun h => ha (Finset.mem_powerset.mp hA h)
    rw [weight_insert_present q s A a ha (Finset.mem_powerset.mp hA),
      Finset.card_insert_of_notMem hn]
    ring

private lemma min_successor (k m : ℕ) :
    min (k : ℝ) ((m + 1 : ℕ) : ℝ) =
      min (k : ℝ) (m : ℝ) + if m < k then 1 else 0 := by
  by_cases h : m < k
  · have hm : (m : ℝ) ≤ k := by exact_mod_cast h.le
    have hm1 : ((m + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast h
    rw [if_pos h, min_eq_right hm, min_eq_right hm1]
    push_cast
    rfl
  · have hm : (k : ℝ) ≤ m := by exact_mod_cast (Nat.le_of_not_gt h)
    have hm1 : (k : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.le_of_not_gt h).trans (Nat.le_succ m)
    rw [if_neg h, min_eq_left hm, min_eq_left hm1]
    ring

private lemma average_min_insert (q : α → ℝ) (s : Finset α) (a : α)
    (ha : a ∉ s) (k : ℕ) :
    average q (insert a s) (fun m => min (k : ℝ) m) =
      average q s (fun m => min (k : ℝ) m) + q a * cut q k s := by
  rw [average_insert q s a ha]
  have hshift : average q s (fun m => min (k : ℝ) (m + 1 : ℕ)) =
      average q s (fun m => min (k : ℝ) m) + cut q k s := by
    unfold average cut
    simp_rw [min_successor, mul_add]
    rw [Finset.sum_add_distrib]
    congr 1
    simp_rw [mul_ite, mul_one, mul_zero]
    exact (Finset.sum_filter _ _).symm
  rw [hshift]
  ring

private lemma average_pow (q : α → ℝ) (s : Finset α) (t : ℝ) :
    average q s (fun m => t ^ m) = ∏ i ∈ s, (1 - q i + q i * t) := by
  calc
    average q s (fun m => t ^ m) = ∏ i ∈ s, (q i * t + (1 - q i)) := by
      rw [average, Finset.prod_add]
      apply Finset.sum_congr rfl
      intro A hA
      unfold weight
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      ring
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i hi
      ring

private lemma average_one (q : α → ℝ) (s : Finset α) :
    average q s (fun _ => 1) = 1 := by
  simpa using average_pow q s 1

private lemma average_sub (q : α → ℝ) (s : Finset α) (f g : ℕ → ℝ) :
    average q s (fun m => f m - g m) = average q s f - average q s g := by
  simp [average, mul_sub, Finset.sum_sub_distrib]

private lemma weight_nonneg (q : α → ℝ) (hq0 : ∀ i, 0 ≤ q i)
    (hq1 : ∀ i, q i ≤ 1) (s A : Finset α) : 0 ≤ weight q s A := by
  exact mul_nonneg (Finset.prod_nonneg (fun i _ => hq0 i))
    (Finset.prod_nonneg (fun i _ => sub_nonneg.mpr (hq1 i)))

variable [LinearOrder α]

private lemma average_min_eq_sum (q : α → ℝ) (k : ℕ) (s : Finset α) :
    average q s (fun m => min (k : ℝ) m) =
      ∑ i ∈ s, cut q k (s.filter (· < i)) * q i := by
  induction s using Finset.induction_on_max with
  | empty => simp [average, weight]
  | insert a s hmax ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hmax a h)
    rw [average_min_insert q s a ha k, ih, Finset.sum_insert ha]
    have hm : (insert a s).filter (· < a) = s := by
      rw [Finset.filter_insert, if_neg (lt_irrefl a), Finset.filter_true_of_mem hmax]
    rw [hm]
    have he : ∑ i ∈ s, cut q k ((insert a s).filter (· < i)) * q i =
        ∑ i ∈ s, cut q k (s.filter (· < i)) * q i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.filter_insert, if_neg (hmax i hi).not_gt]
    rw [he]
    ring

private lemma one_sub_prod_eq_sum (p : α → ℝ) (s : Finset α) :
    1 - ∏ i ∈ s, (1 - p i) =
      ∑ i ∈ s, (∏ l ∈ s.filter (· < i), (1 - p l)) * p i := by
  have h := Finset.prod_one_add_ordered s (fun i => -p i)
  simp only [← sub_eq_add_neg] at h
  have he : (∑ i ∈ s, -p i * ∏ l ∈ s.filter (· < i), (1 - p l)) =
      -(∑ i ∈ s, (∏ l ∈ s.filter (· < i), (1 - p l)) * p i) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [he] at h
  linarith

-- This elementary bound is also used in the accepted proof of the full
-- partition-SPM theorem (public proof namespace D5583, lemma min_ge_pow).
private lemma geometric_le_min (k m : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) * (1 - (1 - 1 / (k : ℝ)) ^ m) ≤ min (k : ℝ) m := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hr0 : 0 ≤ 1 - 1 / (k : ℝ) := by
    rw [sub_nonneg, div_le_one hk0]
    exact hk1
  apply le_min
  · nlinarith [pow_nonneg hr0 m]
  · have hrec : 1 / (k : ℝ) ≤ 1 := (div_le_one hk0).mpr hk1
    have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 / (k : ℝ)) by linarith) m
    rw [← sub_eq_add_neg] at hbern
    have hcancel : (k : ℝ) * (1 + (m : ℝ) * -(1 / (k : ℝ))) = k - m := by
      field_simp
      ring
    nlinarith

private lemma average_mul (q : α → ℝ) (s : Finset α) (c : ℝ) (f : ℕ → ℝ) :
    average q s (fun m => c * f m) = c * average q s f := by
  unfold average
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro A hA
  ring

private lemma expected_min_bound (q : α → ℝ) (hq0 : ∀ i, 0 ≤ q i)
    (hq1 : ∀ i, q i ≤ 1) (k : ℕ) (hk : 1 ≤ k) (s : Finset α) :
    (k : ℝ) * (1 - ∏ i ∈ s, (1 - q i / k)) ≤
      average q s (fun m => min (k : ℝ) m) := by
  have hbound : average q s (fun m => (k : ℝ) * (1 - (1 - 1 / (k : ℝ)) ^ m)) ≤
      average q s (fun m => min (k : ℝ) m) := by
    apply Finset.sum_le_sum
    intro A hA
    exact mul_le_mul_of_nonneg_left (geometric_le_min k A.card hk)
      (weight_nonneg q hq0 hq1 s A)
  have hprod : (∏ i ∈ s, (1 - q i + q i * (1 - 1 / (k : ℝ)))) =
      ∏ i ∈ s, (1 - q i / k) := by
    apply Finset.prod_congr rfl
    intro i hi
    ring
  rw [average_mul, average_sub, average_one, average_pow, hprod] at hbound
  exact hbound

end R5Comb1654Prefix

open SeqPostedPricing.PartitionSPM R5Comb1654Prefix

theorem solution {n : ℕ} (k : ℕ) (q : Fin n → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) (hsum : ∑ i, q i ≤ k) (j : ℕ) :
    (k : ℝ) * ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < j),
        (∏ l ∈ Finset.univ.filter (· < i), (1 - q l / k)) * (q i / k)
      ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < j), kOfferProb k q i * q i := by
  classical
  by_cases hk : k = 0
  · subst k
    simp [kOfferProb]
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
  let S := Finset.univ.filter (fun i : Fin n => i.val < j)
  have hpred (i : Fin n) (hi : i ∈ S) :
      S.filter (· < i) = Finset.univ.filter (· < i) := by
    have hij : i.val < j := (Finset.mem_filter.mp hi).2
    ext l
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.right, fun h => ⟨lt_trans h hij, h⟩⟩
  have hleft : (∑ i ∈ S,
        (∏ l ∈ Finset.univ.filter (· < i), (1 - q l / k)) * (q i / k)) =
      1 - ∏ i ∈ S, (1 - q i / k) := by
    calc
      _ = ∑ i ∈ S, (∏ l ∈ S.filter (· < i), (1 - q l / k)) * (q i / k) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hpred i hi]
      _ = _ := (one_sub_prod_eq_sum (fun i => q i / k) S).symm
  have hright : (∑ i ∈ S, kOfferProb k q i * q i) =
      average q S (fun m => min (k : ℝ) m) := by
    calc
      _ = ∑ i ∈ S, cut q k (S.filter (· < i)) * q i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hpred i hi]
        rfl
      _ = _ := (average_min_eq_sum q k S).symm
  change (k : ℝ) * (∑ i ∈ S,
      (∏ l ∈ Finset.univ.filter (· < i), (1 - q l / k)) * (q i / k)) ≤
    ∑ i ∈ S, kOfferProb k q i * q i
  rw [hleft, hright]
  exact expected_min_bound q hq0 hq1 k hk1 S

#print axioms solution
