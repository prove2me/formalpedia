-- Prove2me | solution 1 for IntervalMaxCutEPTAS.Scheme.lemma_4_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:16:05.287293+00:00
-- url     : https://prove2.me/submissions/68009a0f-785d-4fc7-a5e2-6da32a860393

import Mathlib
import Definitions.hex_22.hex_cb.Def_IntervalMaxCutEPTAS_Scheme_Hierarchy

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.MB

open IntervalMaxCutEPTAS.Scheme Classical

def LL (n : ℕ) : ℕ := Nat.clog 2 (2 * n + 1) + 2

theorem fourM (n : ℕ) : 4 * bigM n = 2 ^ LL n := by
  unfold bigM LL; rw [pow_add]; ring

theorem eightM (n : ℕ) : 8 * bigM n = 2 ^ (LL n + 1) := by
  unfold bigM LL; rw [pow_add, pow_add]; ring

theorem twoM (n : ℕ) : 2 * bigM n = 2 ^ (LL n - 1) := by
  unfold bigM LL
  rw [show Nat.clog 2 (2 * n + 1) + 2 - 1 = Nat.clog 2 (2 * n + 1) + 1 by omega, pow_add]; ring

theorem log_fourM (n : ℕ) : Nat.log 2 (4 * bigM n) = LL n := by
  rw [fourM, Nat.log_pow (by norm_num)]

theorem LL_ge (n : ℕ) : 2 ≤ LL n := by unfold LL; omega

theorem depth_spec {C : ℕ} (hC : 1 ≤ C) :
    2 ^ cellDepth C ≤ C ∧ C < 2 ^ (cellDepth C + 1) :=
  ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) C⟩

theorem depth_eq {C d : ℕ} (h1 : 2 ^ d ≤ C) (h2 : C < 2 ^ (d + 1)) : cellDepth C = d :=
  Nat.log_eq_of_pow_le_of_lt_pow h1 h2

theorem depth_le {n C : ℕ} (hC : IsCell n C) : cellDepth C ≤ LL n := by
  have h := (depth_spec hC.1).1
  have h2 : C < 2 ^ (LL n + 1) := by rw [← eightM]; exact hC.2
  by_contra hc
  have : 2 ^ (LL n + 1) ≤ 2 ^ cellDepth C := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem len_eq {n C : ℕ} (hC : IsCell n C) : cellLen n C = 2 ^ (LL n - cellDepth C) := by
  unfold cellLen; rw [fourM, Nat.pow_div (depth_le hC) (by norm_num)]

theorem len_pos {n C : ℕ} (hC : IsCell n C) : 1 ≤ cellLen n C := by
  rw [len_eq hC]; exact Nat.one_le_two_pow

theorem lo_eq (n C : ℕ) :
    cellLo n C = -2 * (bigM n : ℤ) + ((C - 2 ^ cellDepth C : ℕ) : ℤ) * (cellLen n C : ℤ) := rfl

theorem hi_eq (n C : ℕ) : cellHi n C = cellLo n C + cellLen n C := rfl

theorem len_ge_two_iff {n C : ℕ} (hC : IsCell n C) : 2 ≤ cellLen n C ↔ cellDepth C < LL n := by
  rw [len_eq hC]
  constructor
  · intro h; by_contra hc
    rw [show LL n - cellDepth C = 0 by omega] at h; simp at h
  · intro h
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem child_facts {n C : ℕ} (hC : IsCell n C) (h2 : 2 ≤ cellLen n C) (j : ℕ) (hj : j < 2) :
    IsCell n (2 * C + j) ∧ cellDepth (2 * C + j) = cellDepth C + 1 ∧
      2 * cellLen n (2 * C + j) = cellLen n C ∧
      cellLo n (2 * C + j) = cellLo n C + j * cellLen n (2 * C + j) := by
  have hd := (len_ge_two_iff hC).1 h2
  obtain ⟨d1, d2⟩ := depth_spec hC.1
  have hdep : cellDepth (2 * C + j) = cellDepth C + 1 := by
    apply depth_eq
    · rw [pow_succ]; omega
    · rw [pow_succ, pow_succ] at *; omega
  have hcell : IsCell n (2 * C + j) := by
    refine ⟨by omega, ?_⟩
    have : 2 ^ (cellDepth C + 2) ≤ 2 ^ (LL n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [eightM]
    have e : 2 ^ (cellDepth C + 2) = 4 * 2 ^ cellDepth C := by rw [pow_add]; ring
    rw [pow_succ] at d2
    omega
  have hlen : 2 * cellLen n (2 * C + j) = cellLen n C := by
    rw [len_eq hC, len_eq hcell, hdep]
    rw [show LL n - cellDepth C = (LL n - (cellDepth C + 1)) + 1 by omega, pow_succ]; ring
  refine ⟨hcell, hdep, hlen, ?_⟩
  rw [lo_eq, lo_eq, hdep]
  have e1 : 2 * C + j - 2 ^ (cellDepth C + 1) = 2 * (C - 2 ^ cellDepth C) + j := by
    rw [pow_succ]; omega
  rw [e1]
  have := hlen
  push_cast
  rw [← hlen]; push_cast; ring

theorem child0 {n C : ℕ} (hC : IsCell n C) (h2 : 2 ≤ cellLen n C) :
    IsCell n (2 * C) ∧ cellDepth (2 * C) = cellDepth C + 1 ∧
      2 * cellLen n (2 * C) = cellLen n C ∧ cellLo n (2 * C) = cellLo n C := by
  have := child_facts hC h2 0 (by norm_num); simpa using this

theorem child1 {n C : ℕ} (hC : IsCell n C) (h2 : 2 ≤ cellLen n C) :
    IsCell n (2 * C + 1) ∧ cellDepth (2 * C + 1) = cellDepth C + 1 ∧
      2 * cellLen n (2 * C + 1) = cellLen n C ∧
      cellLo n (2 * C + 1) = cellLo n C + cellLen n (2 * C + 1) := by
  have := child_facts hC h2 1 (by norm_num); simpa using this

theorem parent_facts {n C : ℕ} (hC : IsCell n C) (h2 : 2 ≤ C) :
    IsCell n (C / 2) ∧ 2 ≤ cellLen n (C / 2) ∧ cellDepth (C / 2) + 1 = cellDepth C ∧
      cellLo n (C / 2) ≤ cellLo n C ∧ cellHi n C ≤ cellHi n (C / 2) ∧
      2 * cellLen n C = cellLen n (C / 2) := by
  have hP : IsCell n (C / 2) := ⟨by omega, by have := hC.2; omega⟩
  obtain ⟨d1, d2⟩ := depth_spec hC.1
  have hdC : 1 ≤ cellDepth C := by
    by_contra h; rw [show cellDepth C = 0 by omega] at d2; simp at d2; omega
  have hdP : cellDepth (C / 2) + 1 = cellDepth C := by
    have : cellDepth (C / 2) = cellDepth C - 1 := by
      apply depth_eq
      · rw [Nat.le_div_iff_mul_le (by norm_num), ← pow_succ, show cellDepth C - 1 + 1 = cellDepth C by omega]
        exact d1
      · rw [Nat.div_lt_iff_lt_mul (by norm_num), ← pow_succ, show cellDepth C - 1 + 1 + 1 = cellDepth C + 1 by omega]
        exact d2
    omega
  have hlen2 : 2 ≤ cellLen n (C / 2) := by
    rw [len_ge_two_iff hP]; have := depth_le hC; omega
  refine ⟨hP, hlen2, hdP, ?_⟩
  rcases Nat.even_or_odd C with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hc : C = 2 * (C / 2) + 0 := by omega
    obtain ⟨_, _, e3, e4⟩ := child_facts hP hlen2 0 (by norm_num)
    rw [← hc] at e3 e4
    refine ⟨by rw [e4]; simp, ?_, e3⟩
    rw [hi_eq, hi_eq, e4, ← e3]; push_cast
    linarith [show (0:ℤ) ≤ cellLen n C from by positivity]
  · have hc : C = 2 * (C / 2) + 1 := by omega
    obtain ⟨_, _, e3, e4⟩ := child_facts hP hlen2 1 (by norm_num)
    rw [← hc] at e3 e4
    refine ⟨by rw [e4]; simp, ?_, e3⟩
    rw [hi_eq, hi_eq, e4, ← e3]; push_cast
    linarith [show (0:ℤ) ≤ cellLen n C from by positivity]

theorem anc_facts {n C : ℕ} (hC : IsCell n C) (k : ℕ) (hk : k ≤ cellDepth C) :
    IsCell n (C / 2 ^ k) ∧ cellDepth (C / 2 ^ k) + k = cellDepth C ∧
      cellLo n (C / 2 ^ k) ≤ cellLo n C ∧ cellHi n C ≤ cellHi n (C / 2 ^ k) ∧
      cellLen n C * 2 ^ k = cellLen n (C / 2 ^ k) := by
  induction k with
  | zero => simp [hC]
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (by omega)
    have hge : 2 ≤ C / 2 ^ k := by
      obtain ⟨d1, _⟩ := depth_spec h1.1
      have : 1 ≤ cellDepth (C / 2 ^ k) := by omega
      have : 2 ^ 1 ≤ 2 ^ cellDepth (C / 2 ^ k) := Nat.pow_le_pow_right (by norm_num) this
      omega
    obtain ⟨p1, _, p3, p4, p5, p6⟩ := parent_facts h1 hge
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    refine ⟨p1, by omega, le_trans p4 h3, le_trans h4 p5, ?_⟩
    rw [← p6, ← h5]; ring

theorem anc_zero {C k : ℕ} (hk : cellDepth C < k) (hC : 1 ≤ C) : C / 2 ^ k = 0 := by
  apply Nat.div_eq_of_lt
  calc C < 2 ^ (cellDepth C + 1) := (depth_spec hC).2
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk

theorem subtree_facts {n X C : ℕ} (hC : IsCell n C) (hX : 1 ≤ X) (h : InSubtree X C) :
    ∃ k, k ≤ cellDepth C ∧ X = C / 2 ^ k ∧ IsCell n X ∧ cellDepth X + k = cellDepth C ∧
      cellLo n X ≤ cellLo n C ∧ cellHi n C ≤ cellHi n X ∧ cellLen n C * 2 ^ k = cellLen n X := by
  obtain ⟨k, hk⟩ := h
  have hkd : k ≤ cellDepth C := by
    by_contra hc; rw [anc_zero (by omega) hC.1] at hk; omega
  subst hk
  exact ⟨k, hkd, rfl, anc_facts hC k hkd⟩

theorem same_depth {n X Y : ℕ} (hX : IsCell n X) (hY : IsCell n Y)
    (hd : cellDepth X = cellDepth Y) (hne : X ≠ Y) :
    cellHi n X ≤ cellLo n Y ∨ cellHi n Y ≤ cellLo n X := by
  have hl : cellLen n X = cellLen n Y := by unfold cellLen; rw [hd]
  obtain ⟨x1, _⟩ := depth_spec hX.1
  obtain ⟨y1, _⟩ := depth_spec hY.1
  rw [hi_eq, hi_eq, lo_eq, lo_eq, hd, hl]
  rw [hd] at x1
  rcases lt_or_gt_of_ne hne with h | h
  · left
    have : X - 2 ^ cellDepth Y + 1 ≤ Y - 2 ^ cellDepth Y := by omega
    have hc : ((X - 2 ^ cellDepth Y + 1 : ℕ) : ℤ) ≤ ((Y - 2 ^ cellDepth Y : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at hc
    have : (0 : ℤ) ≤ cellLen n Y := by positivity
    nlinarith
  · right
    have : Y - 2 ^ cellDepth Y + 1 ≤ X - 2 ^ cellDepth Y := by omega
    have hc : ((Y - 2 ^ cellDepth Y + 1 : ℕ) : ℤ) ≤ ((X - 2 ^ cellDepth Y : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at hc
    have : (0 : ℤ) ≤ cellLen n Y := by positivity
    nlinarith

theorem insub_refl (C : ℕ) : InSubtree C C := ⟨0, by simp⟩

theorem insub_trans {X Y Z : ℕ} (h1 : InSubtree X Y) (h2 : InSubtree Y Z) : InSubtree X Z := by
  obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2
  exact ⟨j + i, by rw [pow_add, ← Nat.div_div_eq_div_mul, hj, hi]⟩

theorem chain {X Y C : ℕ} (h1 : InSubtree X C) (h2 : InSubtree Y C) : Comparable X Y := by
  obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2
  rcases le_total i j with h | h
  · right; refine ⟨j - i, ?_⟩
    rw [← hi, ← hj, Nat.div_div_eq_div_mul, ← pow_add, show i + (j - i) = j by omega]
  · left; refine ⟨i - j, ?_⟩
    rw [← hi, ← hj, Nat.div_div_eq_div_mul, ← pow_add, show j + (i - j) = i by omega]

theorem incomparable_disjoint {n X Y : ℕ} (hX : IsCell n X) (hY : IsCell n Y)
    (h : ¬ Comparable X Y) : cellHi n X ≤ cellLo n Y ∨ cellHi n Y ≤ cellLo n X := by
  rcases le_total (cellDepth X) (cellDepth Y) with hd | hd
  · obtain ⟨z1, z2, z3, z4, z5⟩ := anc_facts hY (cellDepth Y - cellDepth X) (by omega)
    have hne : X ≠ Y / 2 ^ (cellDepth Y - cellDepth X) := by
      intro he; apply h; left; exact ⟨_, he.symm⟩
    have hlo := (len_pos hY)
    rcases same_depth hX z1 (by omega) hne with h1 | h1
    · left; have : cellLo n Y ≤ cellHi n Y := by rw [hi_eq]; omega
      have : cellLo n (Y / 2 ^ (cellDepth Y - cellDepth X)) ≤ cellLo n Y := z3
      omega
    · right; omega
  · obtain ⟨z1, z2, z3, z4, z5⟩ := anc_facts hX (cellDepth X - cellDepth Y) (by omega)
    have hne : Y ≠ X / 2 ^ (cellDepth X - cellDepth Y) := by
      intro he; apply h; right; exact ⟨_, he.symm⟩
    rcases same_depth hY z1 (by omega) hne with h1 | h1
    · right; omega
    · left; omega

section Vert
variable {n : ℕ} (P : Setup n)

theorem rankLen_pos (v : Fin n) : 1 ≤ rankLen P v := by
  unfold rankLen; have := P.ρ.lt v; omega

theorem scale_le (v : Fin n) : scale P v ≤ rankLen P v ∧ rankLen P v < 2 * scale P v := by
  unfold scale
  have h1 := rankLen_pos P v
  refine ⟨Nat.pow_log_le_self 2 (by omega), ?_⟩
  have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (rankLen P v)
  rw [pow_succ] at this; omega

theorem scale_pos (v : Fin n) : 1 ≤ scale P v := Nat.one_le_two_pow

theorem roundUnit_facts (v : Fin n) :
    1 ≤ roundUnit P v ∧ scale P v ≤ roundUnit P v * 2 ^ P.b ∧
      (roundUnit P v = 1 ∨ roundUnit P v * 2 ^ P.b = scale P v) ∧
      ∃ e, roundUnit P v = 2 ^ e := by
  unfold roundUnit scale
  set e := Nat.log 2 (rankLen P v)
  rcases le_or_gt P.b e with h | h
  · have hd : 2 ^ e / 2 ^ P.b = 2 ^ (e - P.b) := Nat.pow_div h (by norm_num)
    rw [hd]
    have h1 : 1 ≤ 2 ^ (e - P.b) := Nat.one_le_two_pow
    rw [max_eq_right h1]
    have : 2 ^ (e - P.b) * 2 ^ P.b = 2 ^ e := by rw [← pow_add]; congr 1; omega
    exact ⟨h1, this.ge, Or.inr this, _, rfl⟩
  · have hd : 2 ^ e / 2 ^ P.b = 0 :=
      Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) h)
    rw [hd, max_eq_left (Nat.zero_le 1), one_mul]
    exact ⟨le_refl 1, (Nat.pow_lt_pow_right (by norm_num) h).le, Or.inl rfl, 0, by simp⟩

theorem ceil_mul_bounds (x : ℤ) (h : ℕ) (hh : 1 ≤ h) :
    x ≤ (h : ℤ) * ⌈((x : ℚ) / (h : ℚ))⌉ ∧ (h : ℤ) * ⌈((x : ℚ) / (h : ℚ))⌉ < x + h := by
  have hq : (0 : ℚ) < h := by exact_mod_cast hh
  have c1 := Int.le_ceil ((x : ℚ) / h)
  have c2 := Int.ceil_lt_add_one ((x : ℚ) / h)
  constructor
  · have : (x : ℚ) ≤ (h : ℚ) * (⌈(x : ℚ) / h⌉ : ℚ) := by
      rw [div_le_iff₀ hq] at c1; linarith
    exact_mod_cast this
  · have : (h : ℚ) * (⌈(x : ℚ) / h⌉ : ℚ) < x + h := by
      have := mul_lt_mul_of_pos_left c2 hq
      rw [mul_add, mul_div_cancel₀ _ hq.ne'] at this; linarith
    exact_mod_cast this

theorem floor_mul_bounds (x : ℤ) (h : ℕ) (hh : 1 ≤ h) :
    (h : ℤ) * ⌊((x : ℚ) / (h : ℚ))⌋ ≤ x ∧ x - h < (h : ℤ) * ⌊((x : ℚ) / (h : ℚ))⌋ := by
  have hq : (0 : ℚ) < h := by exact_mod_cast hh
  have c1 := Int.floor_le ((x : ℚ) / h)
  have c2 := Int.lt_floor_add_one ((x : ℚ) / h)
  constructor
  · have : (h : ℚ) * (⌊(x : ℚ) / h⌋ : ℚ) ≤ x := by
      rw [le_div_iff₀ hq] at c1; linarith
    exact_mod_cast this
  · have : (x : ℚ) - h < (h : ℚ) * (⌊(x : ℚ) / h⌋ : ℚ) := by
      have := mul_lt_mul_of_pos_left c2 hq
      rw [mul_add, mul_div_cancel₀ _ hq.ne'] at this; linarith
    exact_mod_cast this

theorem round_A (v : Fin n) : sl P v ≤ A P v ∧ A P v < sl P v + roundUnit P v := by
  unfold A; exact ceil_mul_bounds _ _ (roundUnit_facts P v).1

theorem round_B (v : Fin n) : B P v ≤ sr P v ∧ sr P v - roundUnit P v < B P v := by
  unfold B; exact floor_mul_bounds _ _ (roundUnit_facts P v).1

theorem round_one (v : Fin n) (h : roundUnit P v = 1) : A P v = sl P v ∧ B P v = sr P v := by
  unfold A B; rw [h]; simp

theorem dvd_A (v : Fin n) : (roundUnit P v : ℤ) ∣ A P v := by unfold A; exact dvd_mul_right _ _
theorem dvd_B (v : Fin n) : (roundUnit P v : ℤ) ∣ B P v := by unfold B; exact dvd_mul_right _ _

theorem sr_sub_sl (v : Fin n) : sr P v - sl P v = rankLen P v := by
  unfold sr sl rankLen; have := P.ρ.lt v; push_cast [Nat.cast_sub this.le]; ring

theorem round_len (hb : 4 ≤ P.b) (v : Fin n) :
    (scale P v : ℤ) ≤ 2 * (B P v - A P v) ∧ B P v - A P v < 2 * (scale P v : ℤ) ∧
      A P v < B P v := by
  obtain ⟨hA1, hA2⟩ := round_A P v
  obtain ⟨hB1, hB2⟩ := round_B P v
  obtain ⟨h1, _, h3, _⟩ := roundUnit_facts P v
  obtain ⟨s1, s2⟩ := scale_le P v
  have sp := scale_pos P v
  have hL := sr_sub_sl P v
  have h16 : 16 ≤ 2 ^ P.b := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ P.b := Nat.pow_le_pow_right (by norm_num) hb
  rcases h3 with h3 | h3
  · obtain ⟨ea, eb⟩ := round_one P v h3
    rw [ea, eb, hL]
    have : (scale P v : ℤ) ≤ rankLen P v := by exact_mod_cast s1
    have : (rankLen P v : ℤ) < 2 * scale P v := by exact_mod_cast s2
    omega
  · have e : (16 * roundUnit P v : ℤ) ≤ scale P v := by
      have : 16 * roundUnit P v ≤ roundUnit P v * 2 ^ P.b := by nlinarith
      exact_mod_cast (h3 ▸ this)
    have : (scale P v : ℤ) ≤ rankLen P v := by exact_mod_cast s1
    have : (rankLen P v : ℤ) < 2 * scale P v := by exact_mod_cast s2
    omega

theorem home_facts (v : Fin n) (hv : ¬ Rejected P v) :
    IsCell n (home P v) ∧ cellLen n (home P v) = homeLen P v ∧
      CellContains n (home P v) (sl P v) (sr P v) := by
  unfold Rejected at hv; push Not at hv
  obtain ⟨C, hC, hlen, hcont⟩ := hv
  suffices hh : home P v = C by rw [hh]; exact ⟨hC, hlen, hcont⟩
  have hd := depth_le hC
  have hl := len_eq hC
  obtain ⟨d1, d2⟩ := depth_spec hC.1
  have hlog : Nat.log 2 (homeLen P v) = LL n - cellDepth C := by
    rw [← hlen, hl, Nat.log_pow (by norm_num)]
  unfold home
  rw [log_fourM, hlog, show LL n - (LL n - cellDepth C) = cellDepth C by omega]
  have hD : (0 : ℤ) < homeLen P v := by rw [← hlen]; exact_mod_cast len_pos hC
  obtain ⟨c1, c2⟩ := hcont
  rw [lo_eq, hlen] at c1
  rw [hi_eq, lo_eq, hlen] at c2
  have hss : sl P v ≤ sr P v := by have := sr_sub_sl P v; omega
  set j := C - 2 ^ cellDepth C with hj
  have hq : (sl P v + 2 * (bigM n : ℤ)) / (homeLen P v : ℤ) = j := by
    apply le_antisymm
    · have : (sl P v + 2 * (bigM n : ℤ)) / (homeLen P v : ℤ) < (j : ℤ) + 1 := by
        rw [Int.ediv_lt_iff_lt_mul hD]; linarith
      omega
    · rw [Int.le_ediv_iff_mul_le hD]; linarith
  rw [hq]; simp; omega

theorem descend_facts (a b : ℤ) : ∀ (f C : ℕ), IsCell n C → CellContains n C a b →
    LL n < cellDepth C + f →
    IsCell n (descend n a b f C) ∧ CellContains n (descend n a b f C) a b ∧
      InSubtree C (descend n a b f C) ∧
      (2 ≤ cellLen n (descend n a b f C) →
        ¬ CellContains n (2 * descend n a b f C) a b ∧
        ¬ CellContains n (2 * descend n a b f C + 1) a b) := by
  intro f
  induction f with
  | zero => intro C hC _ hf; have := depth_le hC; omega
  | succ f ih =>
    intro C hC hcont hf
    simp only [descend]
    by_cases h0 : 2 ≤ cellLen n C ∧ CellContains n (2 * C) a b
    · rw [if_pos h0]
      obtain ⟨e1, e2, _, _⟩ := child0 hC h0.1
      obtain ⟨r1, r2, r3, r4⟩ := ih (2 * C) e1 h0.2 (by omega)
      exact ⟨r1, r2, insub_trans ⟨1, by simp⟩ r3, r4⟩
    · rw [if_neg h0]
      by_cases h1 : 2 ≤ cellLen n C ∧ CellContains n (2 * C + 1) a b
      · rw [if_pos h1]
        obtain ⟨e1, e2, _, _⟩ := child1 hC h1.1
        obtain ⟨r1, r2, r3, r4⟩ := ih (2 * C + 1) e1 h1.2 (by omega)
        exact ⟨r1, r2, insub_trans ⟨1, by simp; omega⟩ r3, r4⟩
      · rw [if_neg h1]
        exact ⟨hC, hcont, insub_refl C, fun h2 => ⟨fun h => h0 ⟨h2, h⟩, fun h => h1 ⟨h2, h⟩⟩⟩

theorem anchor_facts (hb : 4 ≤ P.b) (v : Fin n) (hv : ¬ Rejected P v) :
    IsCell n (anchor P v) ∧ InSubtree (home P v) (anchor P v) ∧
      CellContains n (anchor P v) (A P v) (B P v) ∧
      (2 ≤ cellLen n (anchor P v) →
        ¬ CellContains n (2 * anchor P v) (A P v) (B P v) ∧
        ¬ CellContains n (2 * anchor P v + 1) (A P v) (B P v)) := by
  obtain ⟨h1, h2, h3⟩ := home_facts P v hv
  have hc : CellContains n (home P v) (A P v) (B P v) := by
    obtain ⟨c1, c2⟩ := h3
    exact ⟨lt_of_lt_of_le c1 (round_A P v).1, lt_of_le_of_lt (round_B P v).1 c2⟩
  unfold anchor
  rw [log_fourM]
  obtain ⟨r1, r2, r3, r4⟩ := descend_facts (n := n) (A P v) (B P v) (LL n + 1) (home P v) h1 hc
    (by omega)
  exact ⟨r1, r3, r2, r4⟩

end Vert

section L45
variable {n : ℕ} (P : Setup n)

theorem anchor_len (hb : 4 ≤ P.b) (v : Fin n) (hv : ¬ Rejected P v) :
    cellLen n (anchor P v) ≤ homeLen P v := by
  obtain ⟨a1, a2, -, -⟩ := anchor_facts P hb v hv
  obtain ⟨h1, h2, -⟩ := home_facts P v hv
  obtain ⟨k, -, -, -, -, -, -, e⟩ := subtree_facts a1 h1.1 a2
  rw [← h2, ← e]; exact Nat.le_mul_of_pos_right _ (by positivity)

theorem interval_disjoint (hb : 4 ≤ P.b) (u v : Fin n) (hu : ¬ Rejected P u)
    (hv : ¬ Rejected P v) (h : ¬ Comparable (anchor P u) (anchor P v)) :
    ¬ (max (A P u) (A P v) ≤ min (B P u) (B P v)) := by
  obtain ⟨u1, -, ⟨u3, u4⟩, -⟩ := anchor_facts P hb u hu
  obtain ⟨v1, -, ⟨v3, v4⟩, -⟩ := anchor_facts P hb v hv
  intro hm
  have q1 := le_trans (le_max_left _ _) (le_trans hm (min_le_right _ _))
  have q2 := le_trans (le_max_right _ _) (le_trans hm (min_le_left _ _))
  rcases incomparable_disjoint u1 v1 h with d | d <;> omega

theorem lemma_4_5_pf (hb : 4 ≤ P.b) (hθ : P.θ < 2 * bigM n)
    (v : Fin n) (hv : ¬ Rejected P v) :
    (CellContains n (anchor P v) (A P v) (B P v) ∧
      2 * A P v ≤ 2 * cellLo n (anchor P v) + cellLen n (anchor P v) ∧
      2 * cellLo n (anchor P v) + cellLen n (anchor P v) ≤ 2 * B P v ∧
      2 ≤ cellLen n (anchor P v)) ∧
    (cellLen n (anchor P v) ≤ scale P v * 2 ^ P.b ∧ scale P v < 2 * cellLen n (anchor P v) ∧
      1 ≤ roundUnit P v ∧ cellLen n (anchor P v) ≤ roundUnit P v * 2 ^ (2 * P.b)) ∧
    ((∀ u, ¬ Rejected P u → ¬ Comparable (anchor P u) (anchor P v) →
        ¬ (max (A P u) (A P v) ≤ min (B P u) (B P v))) ∧
      ∀ u w, (H P).Adj u w → Comparable (anchor P u) (anchor P w)) := by
  obtain ⟨a1, -, ⟨c1, c2⟩, a4⟩ := anchor_facts P hb v hv
  obtain ⟨r1, r2, r3⟩ := round_len P hb v
  rw [hi_eq] at c2
  have hl2 : 2 ≤ cellLen n (anchor P v) := by
    have : (2 : ℤ) ≤ cellLen n (anchor P v) := by omega
    exact_mod_cast this
  obtain ⟨n0, n1⟩ := a4 hl2
  obtain ⟨-, -, e0, l0⟩ := child0 a1 hl2
  obtain ⟨-, -, e1, l1⟩ := child1 a1 hl2
  have e0' : (2 * cellLen n (2 * anchor P v) : ℤ) = cellLen n (anchor P v) := by exact_mod_cast e0
  have e1' : (2 * cellLen n (2 * anchor P v + 1) : ℤ) = cellLen n (anchor P v) := by
    exact_mod_cast e1
  unfold CellContains at n0 n1
  rw [hi_eq, l0] at n0
  rw [hi_eq, l1] at n1
  have hal := anchor_len P hb v hv
  have hhs : homeLen P v ≤ scale P v * 2 ^ P.b := min_le_right _ _
  obtain ⟨h1, h2, -, -⟩ := roundUnit_facts P v
  refine ⟨⟨⟨c1, by rw [hi_eq]; exact c2⟩, by omega, by omega, hl2⟩, ⟨by omega, ?_, h1, ?_⟩,
    fun u hu hc => interval_disjoint P hb u v hu hv hc, ?_⟩
  · have : (scale P v : ℤ) < 2 * cellLen n (anchor P v) := by omega
    exact_mod_cast this
  · calc cellLen n (anchor P v) ≤ scale P v * 2 ^ P.b := by omega
      _ ≤ roundUnit P v * 2 ^ P.b * 2 ^ P.b := Nat.mul_le_mul_right _ h2
      _ = roundUnit P v * 2 ^ (2 * P.b) := by rw [mul_assoc, ← pow_add]; ring_nf
  · intro u w huw
    by_contra hc
    exact interval_disjoint P hb u w huw.2.1 huw.2.2.1 hc huw.2.2.2

end L45

section L46
variable {n : ℕ} (P : Setup n)

theorem ediv_inj (X Y d : ℤ) (hd : 0 < d) (hdiv : d ∣ X - Y) (q : X / d = Y / d) : X = Y := by
  have e1 := Int.emod_add_mul_ediv X d
  have e2 := Int.emod_add_mul_ediv Y d
  have e3 : Y % d = X % d := Int.modEq_iff_dvd.mpr hdiv
  rw [q] at e1; linarith

theorem mem_groups_iff (g : Fin n) : g ∈ groups P ↔ IsGroupRep P g := by
  simp [groups]

theorem key_inj (g g' : Fin n) (hg : g ∈ groups P) (hg' : g' ∈ groups P)
    (hk : key P g = key P g') : g = g' := by
  rw [mem_groups_iff] at hg hg'
  have h1 : g' ∈ groupOf P g := by simp [groupOf, hg'.1, hk]
  have h2 : g ∈ groupOf P g' := by simp [groupOf, hg.1, hk]
  exact le_antisymm (hg.2 g' h1) (hg'.2 g h2)

theorem mem_own_iff (C : ℕ) (g : Fin n) : g ∈ own P C ↔ g ∈ groups P ∧ anchor P g = C := by
  simp [own]

theorem lemma_4_6_pf (hb : 4 ≤ P.b) (hθ : P.θ < 2 * bigM n) (C : ℕ) (hC : IsCell n C) :
    (own P C).card ≤ (P.b + 1) * (2 ^ (P.b + 1) + 1) ^ 2 := by
  set m := LL n - cellDepth C with hm
  have hD : cellLen n C = 2 ^ m := len_eq hC
  set μ : ℤ := 2 * cellLo n C + cellLen n C
  let f : Fin n → ℕ × ℕ × ℕ := fun g =>
    (m - Nat.log 2 (rankLen P g),
     ((μ - 2 * A P g) / (2 * (roundUnit P g : ℤ))).toNat,
     ((2 * B P g - μ) / (2 * (roundUnit P g : ℤ))).toNat)

  have F : ∀ g ∈ own P C, Nat.log 2 (rankLen P g) ≤ m ∧ m ≤ Nat.log 2 (rankLen P g) + P.b ∧
      0 ≤ μ - 2 * A P g ∧ μ - 2 * A P g < 2 * roundUnit P g * 2 ^ (P.b + 1) ∧
      0 ≤ 2 * B P g - μ ∧ 2 * B P g - μ < 2 * roundUnit P g * 2 ^ (P.b + 1) := by
    intro g hg
    rw [mem_own_iff] at hg
    obtain ⟨hg1, hg2⟩ := hg
    have hr : ¬ Rejected P g := ((mem_groups_iff P g).1 hg1).1
    obtain ⟨⟨_, a2, a3, _⟩, ⟨b1, b2, b3, _⟩, _⟩ := lemma_4_5_pf P hb hθ g hr
    rw [hg2, hD] at b1 b2
    rw [hg2] at a2 a3
    obtain ⟨-, r2, _⟩ := round_len P hb g
    obtain ⟨-, h2, -, -⟩ := roundUnit_facts P g
    unfold scale at b1 b2 h2 r2
    set e := Nat.log 2 (rankLen P g)
    have i1 : e ≤ m := by
      by_contra hc
      have : 2 ^ (m + 1) ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ] at this; omega
    have i2 : m ≤ e + P.b := by
      rw [← pow_add] at b1
      exact (Nat.pow_le_pow_iff_right (by norm_num)).1 b1
    have h2' : (2 ^ e : ℤ) ≤ roundUnit P g * 2 ^ P.b := by exact_mod_cast h2
    have kk : (4 * 2 ^ e : ℤ) ≤ 2 * roundUnit P g * 2 ^ (P.b + 1) := by
      rw [pow_succ]; nlinarith
    have r2' : B P g - A P g < 2 * (2 ^ e : ℤ) := by exact_mod_cast r2
    refine ⟨i1, i2, by omega, by omega, by omega, by omega⟩
  have hmaps : ∀ g ∈ own P C, f g ∈ Finset.range (P.b + 1) ×ˢ Finset.range (2 ^ (P.b + 1)) ×ˢ
      Finset.range (2 ^ (P.b + 1)) := by
    intro g hg
    obtain ⟨i1, i2, j1, j2, k1, k2⟩ := F g hg
    have hh : (0 : ℤ) < 2 * roundUnit P g := by
      have := (roundUnit_facts P g).1; omega
    simp only [Finset.mem_product, Finset.mem_range, f]
    refine ⟨by omega, ?_, ?_⟩
    · have : (μ - 2 * A P g) / (2 * (roundUnit P g : ℤ)) < 2 ^ (P.b + 1) := by
        rw [Int.ediv_lt_iff_lt_mul hh]; linarith
      have h0 : 0 ≤ (μ - 2 * A P g) / (2 * (roundUnit P g : ℤ)) := Int.ediv_nonneg j1 hh.le
      have hc : ((2 ^ (P.b + 1) : ℕ) : ℤ) = (2 : ℤ) ^ (P.b + 1) := by push_cast; ring
      generalize (μ - 2 * A P g) / (2 * (roundUnit P g : ℤ)) = t at this h0 ⊢
      omega
    · have : (2 * B P g - μ) / (2 * (roundUnit P g : ℤ)) < 2 ^ (P.b + 1) := by
        rw [Int.ediv_lt_iff_lt_mul hh]; linarith
      have h0 : 0 ≤ (2 * B P g - μ) / (2 * (roundUnit P g : ℤ)) := Int.ediv_nonneg k1 hh.le
      have hc : ((2 ^ (P.b + 1) : ℕ) : ℤ) = (2 : ℤ) ^ (P.b + 1) := by push_cast; ring
      generalize (2 * B P g - μ) / (2 * (roundUnit P g : ℤ)) = t at this h0 ⊢
      omega
  have hinj : Set.InjOn f (own P C) := by
    intro g hg g' hg' he
    obtain ⟨i1, i2, j1, j2, k1, k2⟩ := F g hg
    obtain ⟨i1', i2', j1', j2', k1', k2'⟩ := F g' hg'
    simp only [f, Prod.mk.injEq] at he
    obtain ⟨e1, e2, e3⟩ := he
    have hs : scale P g = scale P g' := by unfold scale; congr 1; omega
    have hh : roundUnit P g = roundUnit P g' := by unfold roundUnit; rw [hs]
    have hpos : (0 : ℤ) < 2 * roundUnit P g := by
      have := (roundUnit_facts P g).1; omega
    rw [← hh] at e2 e3
    have q2 : (μ - 2 * A P g) / (2 * (roundUnit P g : ℤ)) =
        (μ - 2 * A P g') / (2 * (roundUnit P g : ℤ)) := by
      have z1 := Int.ediv_nonneg j1 hpos.le
      have z2 := Int.ediv_nonneg (show 0 ≤ μ - 2 * A P g' by omega) hpos.le
      generalize (μ - 2 * A P g) / (2 * (roundUnit P g : ℤ)) = t1 at *
      generalize (μ - 2 * A P g') / (2 * (roundUnit P g : ℤ)) = t2 at *
      omega
    have q3 : (2 * B P g - μ) / (2 * (roundUnit P g : ℤ)) =
        (2 * B P g' - μ) / (2 * (roundUnit P g : ℤ)) := by
      have z1 := Int.ediv_nonneg k1 hpos.le
      have z2 := Int.ediv_nonneg (show 0 ≤ 2 * B P g' - μ by omega) hpos.le
      generalize (2 * B P g - μ) / (2 * (roundUnit P g : ℤ)) = t1 at *
      generalize (2 * B P g' - μ) / (2 * (roundUnit P g : ℤ)) = t2 at *
      omega
    have dA := dvd_A P g; have dA' := dvd_A P g'; have dB := dvd_B P g; have dB' := dvd_B P g'
    rw [← hh] at dA' dB'
    have hA : A P g = A P g' := by
      have := ediv_inj _ _ _ hpos (by
        have : μ - 2 * A P g - (μ - 2 * A P g') = 2 * (A P g' - A P g) := by ring
        rw [this]; exact mul_dvd_mul_left 2 (dvd_sub dA' dA)) q2
      linarith
    have hB : B P g = B P g' := by
      have := ediv_inj _ _ _ hpos (by
        have : 2 * B P g - μ - (2 * B P g' - μ) = 2 * (B P g - B P g') := by ring
        rw [this]; exact mul_dvd_mul_left 2 (dvd_sub dB dB')) q3
      linarith
    rw [Finset.mem_coe, mem_own_iff] at hg hg'
    apply key_inj P g g' hg.1 hg'.1
    simp only [key, hg.2, hg'.2, hs, hA, hB]
  calc (own P C).card ≤ (Finset.range (P.b + 1) ×ˢ Finset.range (2 ^ (P.b + 1)) ×ˢ
      Finset.range (2 ^ (P.b + 1))).card := Finset.card_le_card_of_injOn f hmaps hinj
    _ = (P.b + 1) * (2 ^ (P.b + 1) * 2 ^ (P.b + 1)) := by simp
    _ ≤ (P.b + 1) * (2 ^ (P.b + 1) + 1) ^ 2 := by
      apply Nat.mul_le_mul_left
      rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)

end L46

section L47
variable {n : ℕ} (P : Setup n)

theorem lo_dvd {C : ℕ} (hC : IsCell n C) (hd : 1 ≤ cellDepth C) :
    (cellLen n C : ℤ) ∣ cellLo n C := by
  rw [lo_eq]
  apply dvd_add _ (dvd_mul_left _ _)
  have h1 := depth_le hC
  have : (2 * bigM n : ℕ) = cellLen n C * 2 ^ (cellDepth C - 1) := by
    rw [twoM, len_eq hC, ← pow_add]; congr 1; omega
  have h2 : (2 * (bigM n : ℤ)) = (cellLen n C : ℤ) * 2 ^ (cellDepth C - 1) := by exact_mod_cast this
  rw [show -2 * (bigM n : ℤ) = -(2 * (bigM n : ℤ)) by ring, h2]
  exact (dvd_neg).2 (dvd_mul_right _ _)

theorem meets_iff (g : Fin n) (C : ℕ) (hC : IsCell n C) (hAB : A P g ≤ B P g) :
    Meets P g C ↔ A P g < cellHi n C ∧ cellLo n C < B P g := by
  have hl : (1 : ℤ) ≤ cellLen n C := by exact_mod_cast len_pos hC
  constructor
  · rintro ⟨x, h1, h2, h3, h4⟩
    constructor
    · have : (A P g : ℝ) < cellHi n C := lt_of_le_of_lt h1 h4
      exact_mod_cast this
    · have : (cellLo n C : ℝ) < B P g := lt_of_lt_of_le h3 h2
      exact_mod_cast this
  · rintro ⟨h1, h2⟩
    rw [hi_eq] at h1
    by_cases hA : cellLo n C < A P g
    · refine ⟨A P g, le_refl _, by exact_mod_cast hAB, by exact_mod_cast hA, ?_⟩
      rw [hi_eq]; push_cast; exact_mod_cast h1
    · refine ⟨(cellLo n C : ℝ) + 1 / 2, ?_, ?_, by linarith, ?_⟩
      · have : (A P g : ℝ) ≤ cellLo n C := by exact_mod_cast (not_lt.1 hA)
        linarith
      · have : (cellLo n C : ℝ) + 1 ≤ B P g := by exact_mod_cast h2
        linarith
      · rw [hi_eq]; push_cast
        have : (1 : ℝ) ≤ cellLen n C := by exact_mod_cast hl
        linarith

theorem proper_anc {C X : ℕ} (hC : IsCell n C) (hX : 1 ≤ X) (h : IsProperAncestor X C) :
    ∃ k, 1 ≤ k ∧ k ≤ cellDepth C ∧ X = C / 2 ^ k := by
  obtain ⟨k, hk1, hk⟩ := h
  refine ⟨k, hk1, ?_, hk.symm⟩
  by_contra hc
  rw [anc_zero (by omega) hC.1] at hk; omega

theorem retained_of_groupOf (g u : Fin n) (hu : u ∈ groupOf P g) :
    ¬ Rejected P u ∧ key P u = key P g := by
  simpa [groupOf] using hu

theorem mem_VC (C : ℕ) (v : Fin n) : v ∈ VC P C ↔ ¬ Rejected P v ∧ InSubtree C (anchor P v) := by
  simp [VC]

theorem mem_old (C : ℕ) (g : Fin n) : g ∈ old P C ↔ g ∈ groups P ∧
    IsProperAncestor (anchor P g) C ∧ 2 * P.b ≤ age P g C ∧ Meets P g C := by
  simp [old]

theorem mem_recent (C : ℕ) (g : Fin n) : g ∈ recent P C ↔ g ∈ groups P ∧
    IsProperAncestor (anchor P g) C ∧ age P g C < 2 * P.b ∧ Meets P g C := by
  simp [recent]

theorem VC_inside (hb : 4 ≤ P.b) (C : ℕ) (hC : IsCell n C) (v : Fin n) (hv : v ∈ VC P C) :
    cellLo n C < A P v ∧ A P v < B P v ∧ B P v < cellHi n C ∧
      cellDepth C ≤ cellDepth (anchor P v) := by
  rw [mem_VC] at hv
  obtain ⟨a1, -, ⟨c1, c2⟩, -⟩ := anchor_facts P hb v hv.1
  obtain ⟨k, -, -, -, e1, e2, e3, -⟩ := subtree_facts a1 hC.1 hv.2
  exact ⟨by omega, (round_len P hb v).2.2, by omega, by omega⟩

theorem lemma_4_7_pf (hb : 4 ≤ P.b) (hθ : P.θ < 2 * bigM n)
    (C : ℕ) (hC : IsCell n C) (g : Fin n) (hg : g ∈ old P C) :
    A P g ≤ cellLo n C ∧ cellHi n C ≤ B P g ∧
      ∀ u ∈ groupOf P g, ∀ v ∈ VC P C, (H P).Adj u v := by
  rw [mem_old] at hg
  obtain ⟨hg1, hg2, hg3, hg4⟩ := hg
  have hr : ¬ Rejected P g := ((mem_groups_iff P g).1 hg1).1
  obtain ⟨g1, -, -, -⟩ := anchor_facts P hb g hr
  obtain ⟨k, hk1, hk2, hk⟩ := proper_anc hC g1.1 hg2
  obtain ⟨-, d2, -, -, l5⟩ := anc_facts hC k hk2
  rw [← hk] at d2 l5
  have hage : age P g C = k := by unfold age; omega
  rw [hage] at hg3
  obtain ⟨-, ⟨-, -, -, b4⟩, -⟩ := lemma_4_5_pf P hb hθ g hr
  obtain ⟨-, -, -, ⟨e, he⟩⟩ := roundUnit_facts P g
  have hAB := (round_len P hb g).2.2.le

  have hlh : cellLen n C ≤ roundUnit P g := by
    have : cellLen n C * 2 ^ k ≤ roundUnit P g * 2 ^ k :=
      calc cellLen n C * 2 ^ k ≤ roundUnit P g * 2 ^ (2 * P.b) := by omega
        _ ≤ roundUnit P g * 2 ^ k :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hg3)
    exact Nat.le_of_mul_le_mul_right this (by positivity)
  have hdvd : (cellLen n C : ℤ) ∣ roundUnit P g := by
    rw [len_eq hC, he] at hlh ⊢
    have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 hlh
    exact_mod_cast Nat.pow_dvd_pow 2 this
  obtain ⟨a, ha⟩ := dvd_trans hdvd (dvd_A P g)
  obtain ⟨bb, hbb⟩ := dvd_trans hdvd (dvd_B P g)
  obtain ⟨j, hj⟩ := lo_dvd hC (by omega)
  obtain ⟨m1, m2⟩ := (meets_iff P g C hC hAB).1 hg4
  rw [hi_eq] at m1
  have hl : (0 : ℤ) < cellLen n C := by exact_mod_cast len_pos hC
  have hA : A P g ≤ cellLo n C := by
    rw [ha, hj] at m1 ⊢
    have : a < j + 1 := lt_of_mul_lt_mul_left (by linarith) hl.le
    exact mul_le_mul_of_nonneg_left (by omega) hl.le
  have hB : cellHi n C ≤ B P g := by
    rw [hbb, hi_eq, hj] at *
    have : j < bb := lt_of_mul_lt_mul_left m2 hl.le
    nlinarith
  refine ⟨hA, hB, ?_⟩
  intro u hu v hv
  obtain ⟨hu1, hu2⟩ := retained_of_groupOf P g u hu
  simp only [key, Prod.mk.injEq] at hu2
  obtain ⟨ku1, -, ku3, ku4⟩ := hu2
  obtain ⟨w1, w2, w3, w4⟩ := VC_inside P hb C hC v hv
  have hvr : ¬ Rejected P v := ((mem_VC P C v).1 hv).1
  refine ⟨?_, hu1, hvr, ?_⟩
  · rintro rfl
    rw [ku1] at w4; omega
  · rw [ku3, ku4, hi_eq] at *
    simp only [max_le_iff, le_min_iff]
    omega

end L47

section L48
variable {n : ℕ} (P : Setup n)

theorem self_mem_groupOf (u : Fin n) (hu : ¬ Rejected P u) : u ∈ groupOf P u := by
  simp [groupOf, hu]

theorem groupOf_eq (u w : Fin n) (h : key P u = key P w) : groupOf P u = groupOf P w := by
  ext x; simp [groupOf, h]

theorem rep_facts (u : Fin n) (hu : ¬ Rejected P u) :
    rep P u ∈ groups P ∧ key P (rep P u) = key P u ∧ rep P u ∈ groupOf P u ∧
      ¬ Rejected P (rep P u) := by
  have hne : (groupOf P u).Nonempty := ⟨u, self_mem_groupOf P u hu⟩
  have hrep : rep P u = (groupOf P u).min' hne := by simp [rep, hne]
  have hm : rep P u ∈ groupOf P u := by rw [hrep]; exact Finset.min'_mem _ _
  obtain ⟨h1, h2⟩ := retained_of_groupOf P u _ hm
  refine ⟨?_, h2, hm, h1⟩
  rw [mem_groups_iff]
  refine ⟨h1, fun w hw => ?_⟩
  rw [groupOf_eq P _ _ h2] at hw
  rw [hrep]; exact Finset.min'_le _ _ hw

theorem rep_eq_of_groups (g : Fin n) (hg : g ∈ groups P) : rep P g = g := by
  have hr := ((mem_groups_iff P g).1 hg)
  obtain ⟨h1, h2, h3, -⟩ := rep_facts P g hr.1
  exact key_inj P _ _ h1 hg h2

theorem insub_ne_proper {X C : ℕ} (h : InSubtree X C) (hne : X ≠ C) : IsProperAncestor X C := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_, hk⟩
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0; simp at hk; exact absurd hk.symm hne
  · exact h0

theorem lemma_4_8_pf (hb : 4 ≤ P.b) (hθ : P.θ < 2 * bigM n)
    (C : ℕ) (hC : IsCell n C) (v : Fin n) (hv : v ∈ VC P C) (u : Fin n) (hvu : (H P).Adj v u)
    (hu : u ∉ VC P C) :
    rep P u ∈ recent P C ∪ old P C := by
  have hur : ¬ Rejected P u := hvu.2.2.1
  obtain ⟨r1, r2, -, r4⟩ := rep_facts P u hur
  simp only [key, Prod.mk.injEq] at r2
  obtain ⟨k1, -, k3, k4⟩ := r2
  have hvC := ((mem_VC P C v).1 hv).2
  have hnot : ¬ InSubtree C (anchor P u) := fun h => hu ((mem_VC P C u).2 ⟨hur, h⟩)
  obtain ⟨-, -, -, hcomp⟩ := lemma_4_5_pf P hb hθ v hvu.2.1
  have hc := hcomp v u hvu
  have hpa : IsProperAncestor (anchor P u) C := by
    rcases hc with h | h
    · exact absurd (insub_trans hvC h) hnot
    · rcases chain h hvC with h' | h'
      · exact insub_ne_proper h' (by rintro rfl; exact hnot (insub_refl _))
      · exact absurd h' hnot
  obtain ⟨w1, w2, w3, -⟩ := VC_inside P hb C hC v hv
  have hAB := (round_len P hb (rep P u)).2.2.le
  have hm : Meets P (rep P u) C := by
    rw [meets_iff P _ C hC hAB, k3, k4]
    have := hvu.2.2.2
    simp only [max_le_iff, le_min_iff] at this
    omega
  rw [Finset.mem_union, mem_recent, mem_old, k1]
  have hage : age P (rep P u) C = age P u C := by unfold age; rw [k1]
  rw [hage]
  rcases lt_or_ge (age P u C) (2 * P.b) with h | h
  · exact Or.inl ⟨r1, hpa, h, hm⟩
  · exact Or.inr ⟨r1, hpa, h, hm⟩

end L48

section L49
variable {n : ℕ} (P : Setup n)

theorem pa_depth {C X : ℕ} (hC : IsCell n C) (hX : 1 ≤ X) (h : IsProperAncestor X C) :
    cellDepth X < cellDepth C := by
  obtain ⟨k, hk1, hk2, rfl⟩ := proper_anc hC hX h
  have := (anc_facts hC k hk2).2.1; omega

theorem pa_lt {C X : ℕ} (hC : 1 ≤ C) (h : IsProperAncestor X C) : X < C := by
  obtain ⟨k, hk1, rfl⟩ := h
  exact Nat.div_lt_self (by omega) (Nat.one_lt_two_pow (by omega))

theorem pa_child (C j X : ℕ) (hj : j < 2) :
    IsProperAncestor X (2 * C + j) ↔ X = C ∨ IsProperAncestor X C := by
  have e : ∀ k, (2 * C + j) / 2 ^ (k + 1) = C / 2 ^ k := by
    intro k
    rw [pow_succ, mul_comm (2 ^ k) 2, ← Nat.div_div_eq_div_mul,
      show (2 * C + j) / 2 = C by omega]
  constructor
  · rintro ⟨k, hk1, hk⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [e] at hk
    rcases Nat.eq_zero_or_pos k' with h0 | h0
    · subst h0; left; simpa using hk.symm
    · right; exact ⟨k', h0, hk⟩
  · rintro (rfl | ⟨k, hk1, hk⟩)
    · exact ⟨1, le_refl _, by simpa using e 0⟩
    · exact ⟨k + 1, by omega, by rw [e]; exact hk⟩

theorem anchor_ge_one (hb : 4 ≤ P.b) (g : Fin n) (hg : g ∈ groups P) : 1 ≤ anchor P g :=
  (anchor_facts P hb g ((mem_groups_iff P g).1 hg).1).1.1

theorem meets_mono (g : Fin n) (C C' : ℕ) (h1 : cellLo n C ≤ cellLo n C')
    (h2 : cellHi n C' ≤ cellHi n C) (h : Meets P g C') : Meets P g C := by
  obtain ⟨x, x1, x2, x3, x4⟩ := h
  have : (cellLo n C : ℝ) ≤ cellLo n C' := by exact_mod_cast h1
  have : (cellHi n C' : ℝ) ≤ cellHi n C := by exact_mod_cast h2
  exact ⟨x, x1, x2, by linarith, by linarith⟩

theorem own_card_le (hb : 4 ≤ P.b) (hθ : P.θ < 2 * bigM n) (X : ℕ) :
    (own P X).card ≤ (P.b + 1) * (2 ^ (P.b + 1) + 1) ^ 2 := by
  by_cases hX : IsCell n X
  · exact lemma_4_6_pf P hb hθ X hX
  · have : own P X = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro g hg
      rw [mem_own_iff] at hg
      apply hX; rw [← hg.2]
      exact (anchor_facts P hb g ((mem_groups_iff P g).1 hg.1).1).1
    rw [this]; simp

theorem lemma_4_9_pf (hb : 4 ≤ P.b) (hθ : P.θ < 2 * bigM n)
    (C : ℕ) (hC : IsCell n C) :
    (∀ C', ¬ IsLeaf n C → (C' = 2 * C ∨ C' = 2 * C + 1) →
      recent P C' ⊆ recent P C ∪ own P C ∧
      (old P C ⊆ old P C' ∧ old P C' \ old P C ⊆ recent P C) ∧
      (∀ g ∈ recent P C ∪ own P C, g ∉ recent P C' → g ∉ old P C' →
        ∀ u ∈ groupOf P g, ∀ v ∈ VC P C', ¬ (H P).Adj u v)) ∧
    (own P C).card + (recent P C).card ≤ 2 * P.b * (P.b + 1) * (2 ^ (P.b + 1) + 1) ^ 2 := by
  refine ⟨?_, ?_⟩
  · intro C' hleaf hC'
    have h2 : 2 ≤ cellLen n C := by
      have := len_pos hC; unfold IsLeaf at hleaf; omega
    obtain ⟨j, hj, rfl⟩ : ∃ j, j < 2 ∧ C' = 2 * C + j := by
      rcases hC' with h | h
      · exact ⟨0, by norm_num, by simpa using h⟩
      · exact ⟨1, by norm_num, h⟩
    obtain ⟨c1, c2, c3, c4⟩ := child_facts hC h2 j hj
    have hlo : cellLo n C ≤ cellLo n (2 * C + j) := by
      rw [c4]; have : (0 : ℤ) ≤ (j : ℤ) * cellLen n (2 * C + j) := by positivity
      linarith
    have hhi : cellHi n (2 * C + j) ≤ cellHi n C := by
      rw [hi_eq, hi_eq, c4]
      have e : (cellLen n C : ℤ) = 2 * cellLen n (2 * C + j) := by exact_mod_cast c3.symm
      have : (j : ℤ) ≤ 1 := by exact_mod_cast (show j ≤ 1 by omega)
      have hp : (0 : ℤ) ≤ cellLen n (2 * C + j) := by positivity
      nlinarith

    have hage : ∀ g, cellDepth (anchor P g) ≤ cellDepth C →
        age P g (2 * C + j) = age P g C + 1 := by
      intro g hg; unfold age; omega
    have hageC : ∀ g, anchor P g = C → age P g (2 * C + j) = 1 := by
      intro g hg; unfold age; rw [hg]; omega
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · intro g hg
      rw [mem_recent] at hg
      obtain ⟨g1, g2, g3, g4⟩ := hg
      rw [Finset.mem_union, mem_own_iff, mem_recent]
      rcases (pa_child C j _ hj).1 g2 with h | h
      · exact Or.inr ⟨g1, h⟩
      · have hd := pa_depth hC (anchor_ge_one P hb g g1) h
        rw [hage g hd.le] at g3
        exact Or.inl ⟨g1, h, by omega, meets_mono P g C _ hlo hhi g4⟩
    · intro g hg
      obtain ⟨o1, o2, -⟩ := lemma_4_7_pf P hb hθ C hC g hg
      rw [mem_old] at hg ⊢
      obtain ⟨g1, g2, g3, g4⟩ := hg
      have hd := pa_depth hC (anchor_ge_one P hb g g1) g2
      have hAB := (round_len P hb g).2.2.le
      refine ⟨g1, (pa_child C j _ hj).2 (Or.inr g2), by rw [hage g hd.le]; omega, ?_⟩
      rw [meets_iff P g _ c1 hAB]
      have := len_pos c1
      have : (1 : ℤ) ≤ cellLen n (2 * C + j) := by exact_mod_cast len_pos c1
      rw [hi_eq] at hhi ⊢
      constructor <;> omega
    · intro g hg
      rw [Finset.mem_sdiff, mem_old, mem_old] at hg
      obtain ⟨⟨g1, g2, g3, g4⟩, hn⟩ := hg
      rw [mem_recent]
      rcases (pa_child C j _ hj).1 g2 with h | h
      · rw [hageC g h] at g3; omega
      · have hd := pa_depth hC (anchor_ge_one P hb g g1) h
        rw [hage g hd.le] at g3
        have hm := meets_mono P g C _ hlo hhi g4
        refine ⟨g1, h, ?_, hm⟩
        by_contra hc
        exact hn ⟨g1, h, by omega, hm⟩
    · intro g hg hnr hno u hu v hv hadj
      have g1 : g ∈ groups P := by
        rw [Finset.mem_union, mem_recent, mem_own_iff] at hg
        rcases hg with h | h
        · exact h.1
        · exact h.1
      have hpa : IsProperAncestor (anchor P g) (2 * C + j) := by
        rw [Finset.mem_union, mem_recent, mem_own_iff] at hg
        rcases hg with h | h
        · exact (pa_child C j _ hj).2 (Or.inr h.2.1)
        · exact (pa_child C j _ hj).2 (Or.inl h.2)
      obtain ⟨-, hku⟩ := retained_of_groupOf P g u hu
      simp only [key, Prod.mk.injEq] at hku
      obtain ⟨-, -, k3, k4⟩ := hku
      obtain ⟨w1, w2, w3, -⟩ := VC_inside P hb _ c1 v hv
      have hAB := (round_len P hb g).2.2.le
      have hm : Meets P g (2 * C + j) := by
        rw [meets_iff P g _ c1 hAB, ← k3, ← k4]
        have := hadj.2.2.2
        simp only [max_le_iff, le_min_iff] at this
        omega
      rcases lt_or_ge (age P g (2 * C + j)) (2 * P.b) with h | h
      · exact hnr ((mem_recent P _ g).2 ⟨g1, hpa, h, hm⟩)
      · exact hno ((mem_old P _ g).2 ⟨g1, hpa, h, hm⟩)
  · 
    set K := (P.b + 1) * (2 ^ (P.b + 1) + 1) ^ 2
    have hsub : own P C ∪ recent P C ⊆
        (Finset.range (2 * P.b)).biUnion (fun k => own P (C / 2 ^ k)) := by
      intro g hg
      rw [Finset.mem_biUnion]
      rw [Finset.mem_union] at hg
      rcases hg with hg | hg
      · exact ⟨0, by simp; omega, by simpa using hg⟩
      · rw [mem_recent] at hg
        obtain ⟨g1, g2, g3, -⟩ := hg
        obtain ⟨k, hk1, hk2, hk⟩ := proper_anc hC (anchor_ge_one P hb g g1) g2
        have hd := (anc_facts hC k hk2).2.1
        rw [← hk] at hd
        have : age P g C = k := by unfold age; omega
        exact ⟨k, by simp; omega, (mem_own_iff P _ g).2 ⟨g1, hk⟩⟩
    have hdisj : own P C ∩ recent P C = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro g hg
      rw [Finset.mem_inter, mem_own_iff, mem_recent] at hg
      have := pa_lt hC.1 hg.2.2.1
      rw [hg.1.2] at this; omega
    have hu := Finset.card_union_add_card_inter (own P C) (recent P C)
    rw [hdisj, Finset.card_empty, add_zero] at hu
    rw [← hu]
    calc (own P C ∪ recent P C).card
        ≤ ((Finset.range (2 * P.b)).biUnion (fun k => own P (C / 2 ^ k))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ k ∈ Finset.range (2 * P.b), (own P (C / 2 ^ k)).card := Finset.card_biUnion_le
      _ ≤ ∑ k ∈ Finset.range (2 * P.b), K :=
          Finset.sum_le_sum (fun k _ => own_card_le P hb hθ _)
      _ = 2 * P.b * K := by simp
      _ = 2 * P.b * (P.b + 1) * (2 ^ (P.b + 1) + 1) ^ 2 := by ring

end L49

end IntervalMaxCutEPTAS.MB

open IntervalMaxCutEPTAS.Scheme

theorem solution {n : ℕ} (P : Setup n) (hb : 4 ≤ P.b) (hθ : P.θ < 2 * bigM n)
    (C : ℕ) (hC : IsCell n C) :
    (∀ C', ¬ IsLeaf n C → (C' = 2 * C ∨ C' = 2 * C + 1) →
      recent P C' ⊆ recent P C ∪ own P C ∧
      (old P C ⊆ old P C' ∧ old P C' \ old P C ⊆ recent P C) ∧
      (∀ g ∈ recent P C ∪ own P C, g ∉ recent P C' → g ∉ old P C' →
        ∀ u ∈ groupOf P g, ∀ v ∈ VC P C', ¬ (H P).Adj u v)) ∧
    (own P C).card + (recent P C).card ≤ 2 * P.b * (P.b + 1) * (2 ^ (P.b + 1) + 1) ^ 2 :=
  IntervalMaxCutEPTAS.MB.lemma_4_9_pf P hb hθ C hC
