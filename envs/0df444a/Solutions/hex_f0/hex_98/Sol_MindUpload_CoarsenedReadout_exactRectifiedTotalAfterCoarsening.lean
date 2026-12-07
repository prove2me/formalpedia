-- Prove2me | solution 1 for MindUpload.CoarsenedReadout.exactRectifiedTotalAfterCoarsening
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-06T08:48:21.017068+00:00
-- url     : https://prove2.me/submissions/25d52c76-300c-4970-9360-1773b58f0017

import Mathlib

namespace CoarsenAux

/-- Bool-valued positivity test. -/
def posQ (x : ℤ) : Bool := decide (0 < x)

lemma posQ_eq_true {x : ℤ} : posQ x = true ↔ 0 < x := by simp [posQ]

lemma not_posQ_eq_true {x : ℤ} : ((!posQ x) = true) ↔ ¬ 0 < x := by simp [posQ]

lemma max_zero_add_max_zero_neg (x : ℤ) : x + max 0 (-x) = max 0 x := by
  rcases le_or_gt 0 x with h | h
  · rw [max_eq_right h, show max 0 (-x) = 0 from max_eq_left (by omega)]
    ring
  · rw [show max 0 x = 0 from max_eq_left (by omega), max_eq_right (by omega)]
    ring

/-- The rectified total is the sum over the strictly positive entries. -/
lemma sum_map_max_zero_eq_sum_filter (xs : List ℤ) :
    (xs.map fun x => max 0 x).sum = (xs.filter posQ).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : 0 < x
    · rw [List.map_cons, List.filter_cons_of_pos (by simpa [posQ] using h),
        List.sum_cons, List.sum_cons, max_eq_right (le_of_lt h), ih]
    · rw [List.map_cons, List.filter_cons_of_neg (by simpa [posQ] using h),
        List.sum_cons, show max 0 x = 0 from max_eq_left (by omega)]
      simp [ih]

/-- The sum of the negative parts is the sum of `-x` over the nonpositive entries. -/
lemma sum_map_max_zero_neg_eq (xs : List ℤ) :
    (xs.map fun x => max 0 (-x)).sum
      = ((xs.filter fun x => !posQ x).map fun x => -x).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : 0 < x
    · rw [List.map_cons, List.filter_cons_of_neg (by simpa [posQ] using h),
        List.sum_cons,
        show max 0 (-x) = 0 from max_eq_left (by omega), ih]
      simp
    · rw [List.map_cons, List.filter_cons_of_pos (by simpa [posQ] using h),
        List.map_cons, List.sum_cons, List.sum_cons,
        max_eq_right (by omega), ih]

lemma sum_max_zero_eq_sum_add (xs : List ℤ) :
    (xs.map fun x => max 0 x).sum = xs.sum + (xs.map fun x => max 0 (-x)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.sum_cons, List.map_cons, List.sum_cons, ih,
      ← max_zero_add_max_zero_neg x]
    ring

lemma sum_map_max_zero_of_nonneg (ys : List ℤ) (h : ∀ y ∈ ys, 0 ≤ y) :
    (ys.map fun y => max 0 y).sum = ys.sum := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    have hy : 0 ≤ y := h y (by simp)
    have ih' : (ys.map fun y => max 0 y).sum = ys.sum :=
      ih (fun z hz => h z (by simp [hz]))
    rw [List.map_cons, List.sum_cons, List.sum_cons, max_eq_right hy, ih']

lemma sum_map_max_zero_neg_of_nonneg (zs : List ℤ) (h : ∀ z ∈ zs, 0 ≤ z) :
    (zs.map fun z => max 0 (-z)).sum = 0 := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    have hz : 0 ≤ z := h z (by simp)
    have ih' : (zs.map fun z => max 0 (-z)).sum = 0 :=
      ih (fun w hw => h w (by simp [hw]))
    rw [List.map_cons, List.sum_cons, ih',
      show max 0 (-z) = 0 from max_eq_left (by omega)]
    simp

/-- Filling lemma: a list of length `m` with entries in `[0,B]` and a prescribed
sum `A`, whenever `0 ≤ A ≤ m*B`. -/
lemma exists_list_sum_range (m : ℕ) (B A : ℤ) (hB : 0 ≤ B) (hA0 : 0 ≤ A)
    (hA : A ≤ (m : ℤ) * B) :
    ∃ xs : List ℤ, xs.length = m ∧ xs.sum = A ∧ ∀ x ∈ xs, 0 ≤ x ∧ x ≤ B := by
  induction m generalizing A with
  | zero =>
    have hA0' : A ≤ 0 := by simpa using hA
    refine ⟨[], rfl, ?_, by simp⟩
    show (0 : ℤ) = A
    omega
  | succ m ih =>
    by_cases hAB : A ≤ B
    · have h0 : (0 : ℤ) ≤ (m : ℤ) * B := by
        exact mul_nonneg (by exact_mod_cast Nat.zero_le m) hB
      obtain ⟨rest, hlen, hsum, hmem⟩ := ih 0 le_rfl h0
      refine ⟨A :: rest, by simp [hlen], ?_, ?_⟩
      · simp [hsum]
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨hA0, hAB⟩
        · exact hmem x hx
    · have hBA : B < A := not_le.mp hAB
      have hA' : A ≤ (m : ℤ) * B + B := by
        calc A ≤ ((m + 1 : ℕ) : ℤ) * B := hA
          _ = (m : ℤ) * B + B := by push_cast; ring
      have h0 : 0 ≤ A - B := by omega
      have hle : A - B ≤ (m : ℤ) * B := by omega
      obtain ⟨rest, hlen, hsum, hmem⟩ := ih (A - B) h0 hle
      refine ⟨B :: rest, by simp [hlen], ?_, ?_⟩
      · rw [List.sum_cons, hsum]; omega
      · intro x hx
        rcases List.mem_cons.mp hx with hx | hx
        · rw [hx]; exact ⟨hB, le_refl B⟩
        · exact hmem x hx

end CoarsenAux

open CoarsenAux

theorem solution
    (n : ℕ) (D U T P : ℤ) (hD : 0 ≤ D) (hU : 0 ≤ U) :
    (∃ xs : List ℤ, xs.length = n ∧ xs.sum = T ∧
      (∀ x ∈ xs, -D ≤ x ∧ x ≤ U) ∧ (xs.map fun x => max 0 x).sum = P) ↔
      0 ≤ P ∧ 0 ≤ P-T ∧
      (∃ k : ℕ, k ≤ n ∧ P ≤ (k : ℤ)*U ∧ P-T ≤ (n-k : ℕ)*D) := by
  constructor
  · rintro ⟨xs, hlen, hsum, hbound, hPsum⟩
    have hk_le : (xs.filter posQ).length ≤ n := by
      rw [← hlen]
      exact List.length_filter_le posQ xs
    refine ⟨?_, ?_, (xs.filter posQ).length, hk_le, ?_, ?_⟩
    · -- 0 ≤ P
      rw [← hPsum]
      apply List.sum_nonneg
      intro y hy
      obtain ⟨x, hx, hxy⟩ := List.mem_map.mp hy
      rw [← hxy]
      exact le_max_left 0 x
    · -- 0 ≤ P - T
      have hTP : T ≤ P := by
        rw [← hsum, ← hPsum]
        have h := List.sum_le_sum (l := xs) (f := fun x => x) (g := fun x => max 0 x)
          (fun x _ => le_max_right 0 x)
        simpa using h
      omega
    · -- P ≤ k*U
      rw [← hPsum, sum_map_max_zero_eq_sum_filter]
      have hle : (xs.filter posQ).sum ≤ ((xs.filter posQ).length : ℤ) * U := by
        have h := List.sum_le_card_nsmul (xs.filter posQ) U ?_
        · simpa [nsmul_eq_mul] using h
        · intro x hx
          exact (hbound x (List.mem_of_mem_filter hx)).2
      exact hle
    · -- P - T ≤ (n-k)*D
      have hneg_eq : P - T = (xs.map fun x => max 0 (-x)).sum := by
        have hid : P = T + (xs.map fun x => max 0 (-x)).sum := by
          rw [← hPsum, sum_max_zero_eq_sum_add, hsum]
        omega
      have hneg2 : (xs.map fun x => max 0 (-x)).sum
          = ((xs.filter fun x => !posQ x).map fun x => -x).sum :=
        sum_map_max_zero_neg_eq xs
      have hboundneg : ((xs.filter fun x => !posQ x).map fun x => -x).sum
          ≤ (((xs.filter fun x => !posQ x).map fun x => -x).length : ℤ) * D := by
        have h := List.sum_le_card_nsmul ((xs.filter fun x => !posQ x).map fun x => -x) D ?_
        · simpa [nsmul_eq_mul] using h
        · intro y hy
          obtain ⟨x, hx, hxy⟩ := List.mem_map.mp hy
          obtain ⟨hxmem, hxpos⟩ := List.mem_filter.mp hx
          have hx0 : x ≤ 0 := by
            have h' : ¬ 0 < x := by simpa [posQ] using hxpos
            omega
          have hxD : -D ≤ x := (hbound x hxmem).1
          rw [← hxy]
          omega
      have hlenadd : (xs.filter posQ).length + (xs.filter fun x => !posQ x).length = n := by
        have h := List.length_eq_length_filter_add (l := xs) posQ
        rw [hlen] at h
        omega
      have hm : (xs.filter fun x => !posQ x).length = n - (xs.filter posQ).length := by
        omega
      calc P - T = (xs.map fun x => max 0 (-x)).sum := hneg_eq
        _ = ((xs.filter fun x => !posQ x).map fun x => -x).sum := hneg2
        _ ≤ (((xs.filter fun x => !posQ x).map fun x => -x).length : ℤ) * D := hboundneg
        _ = ((xs.filter fun x => !posQ x).length : ℤ) * D := by rw [List.length_map]
        _ = ((n - (xs.filter posQ).length : ℕ) : ℤ) * D := by rw [hm]
  · rintro ⟨hP0, hPT0, k, hk_le, hkU, hkD⟩
    obtain ⟨ys, hylen, hysum, hymem⟩ := exists_list_sum_range k U P hU hP0 hkU
    obtain ⟨zs, hzlen, hzsum, hzmem⟩ := exists_list_sum_range (n - k) D (P - T) hD hPT0 hkD
    refine ⟨ys ++ zs.map (fun z => -z), ?_, ?_, ?_, ?_⟩
    · rw [List.length_append, List.length_map, hylen, hzlen]
      omega
    · rw [List.sum_append, hysum, ← List.sum_neg, hzsum]
      omega
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨hx0, hxU⟩ := hymem x hx
        exact ⟨by omega, hxU⟩
      · obtain ⟨z, hz, hzx⟩ := List.mem_map.mp hx
        obtain ⟨hz0, hzD⟩ := hzmem z hz
        rw [← hzx]
        exact ⟨by omega, by omega⟩
    · rw [List.map_append, List.sum_append]
      have hys : (ys.map fun y => max 0 y).sum = P := by
        rw [sum_map_max_zero_of_nonneg ys (fun y hy => (hymem y hy).1)]
        exact hysum
      have hzs : ((zs.map fun z => -z).map fun x => max 0 x).sum = 0 := by
        rw [show (zs.map fun z => -z).map (fun x => max 0 x)
              = zs.map (fun z => max 0 (-z)) from by
            rw [List.map_map]; rfl]
        exact sum_map_max_zero_neg_of_nonneg zs (fun z hz => (hzmem z hz).1)
      rw [hys, hzs]
      ring
