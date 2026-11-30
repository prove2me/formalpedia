-- Prove2me | solution 1 for FourBlockIP.Prop12.counterexample
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:24:57.884573+00:00
-- url     : https://prove2.me/submissions/11303ef8-cdb3-4c31-a8b8-1a9f70084a02

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra
open scoped Pointwise
namespace FourBlockIP.Prop12.Aux
open Finset
def Qf (T a c : ℕ) : ℤ := if c ≤ a then (-1) ^ (a - c) else (-1) ^ (a + (2 * T + 1) - c)
def pv (T a : ℕ) : ℕ := if a = 0 then 2 * T else a - 1
theorem entry (T a c : ℕ) (ha : a < 2 * T + 1) (hc : c < 2 * T + 1) :
    Qf T a c + Qf T (pv T a) c = if c = a then 2 else 0 := by
  unfold Qf pv
  by_cases ha0 : a = 0
  · subst ha0
    by_cases hc0 : c = 0
    · subst hc0
      simp only [le_refl, if_true, Nat.sub_self, pow_zero, Nat.zero_le]
      rw [show 2 * T - 0 = 2 * T by omega, pow_mul]; norm_num
    · have h1 : ¬ c ≤ 0 := by omega
      have h2 : c ≤ 2 * T := by omega
      simp only [h1, h2, if_true, if_false, hc0, if_true]
      rw [show 0 + (2 * T + 1) - c = (2 * T - c) + 1 by omega, pow_succ]; ring
  · simp only [ha0, if_false]
    rcases lt_trichotomy c a with h | h | h
    · have h1 : c ≤ a := by omega
      have h2 : c ≤ a - 1 := by omega
      have h3 : c ≠ a := by omega
      simp only [h1, h2, h3, if_true, if_false]
      rw [show a - c = (a - 1 - c) + 1 by omega, pow_succ]; ring
    · subst h
      have h2 : ¬ c ≤ c - 1 := by omega
      simp only [le_refl, h2, if_true, if_false, Nat.sub_self, pow_zero]
      rw [show c - 1 + (2 * T + 1) - c = 2 * T by omega, pow_mul]; norm_num
    · have h1 : ¬ c ≤ a := by omega
      have h2 : ¬ c ≤ a - 1 := by omega
      have h3 : c ≠ a := by omega
      simp only [h1, h2, h3, if_false]
      rw [show a + (2 * T + 1) - c = (a - 1 + (2 * T + 1) - c) + 1 by omega, pow_succ]; ring
theorem qrel (T : ℕ) (x : ℕ → ℤ) (a : ℕ) (ha : a < 2 * T + 1) :
    (∑ c ∈ range (2 * T + 1), Qf T a c * x c) + (∑ c ∈ range (2 * T + 1), Qf T (pv T a) c * x c)
      = 2 * x a := by
  rw [← sum_add_distrib]
  have : ∀ c ∈ range (2 * T + 1), Qf T a c * x c + Qf T (pv T a) c * x c =
      if c = a then 2 * x a else 0 := by
    intro c hc
    rw [← add_mul, entry T a c ha (mem_range.mp hc)]
    split_ifs with h
    · rw [h]
    · simp
  rw [sum_congr rfl this, sum_ite_eq' (range (2 * T + 1)) a, if_pos (mem_range.mpr ha)]
theorem pv_lt (T a : ℕ) (ha : a < 2 * T + 1) : pv T a < 2 * T + 1 := by
  unfold pv; split_ifs <;> omega
theorem const_of_pv (T : ℕ) (f : ℕ → ℤ) (h : ∀ a, a < 2 * T + 1 → f a = f (pv T a)) :
    ∀ a, a < 2 * T + 1 → f a = f 0 := by
  intro a
  induction a with
  | zero => intro _; rfl
  | succ a ih =>
    intro ha
    have := h (a + 1) ha
    simp only [pv, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at this
    rw [this]; exact ih (by omega)
theorem key (T : ℕ) (x u : ℕ → ℤ) (hx : ∀ a, a < 2 * T + 1 → x a = 0 ∨ x a = 1)
    (hu : ∀ a, a < 2 * T + 1 → u a = 0 ∨ u a = 1)
    (hQ : ∀ a, a < 2 * T + 1 → ∑ c ∈ range (2 * T + 1), Qf T a c * x c = u a) :
    (∀ a, a < 2 * T + 1 → x a = u a) ∧ ∀ a, a < 2 * T + 1 → x a = x 0 := by
  have h2 : ∀ a, a < 2 * T + 1 → u a + u (pv T a) = 2 * x a := by
    intro a ha
    rw [← hQ a ha, ← hQ _ (pv_lt T a ha)]; exact qrel T x a ha
  have hxu : ∀ a, a < 2 * T + 1 → x a = u a ∧ u (pv T a) = u a := by
    intro a ha
    have e := h2 a ha
    rcases hx a ha with h | h <;> rcases hu a ha with h' | h' <;>
      rcases hu _ (pv_lt T a ha) with h'' | h'' <;> omega
  refine ⟨fun a ha => (hxu a ha).1, ?_⟩
  have hc := const_of_pv T u (fun a ha => ((hxu a ha).2).symm)
  intro a ha
  rw [(hxu a ha).1, (hxu 0 (by omega)).1, hc a ha]
theorem rowsum (T a : ℕ) (ha : a < 2 * T + 1) : ∑ c ∈ range (2 * T + 1), Qf T a c = 1 := by
  set s : ℕ → ℤ := fun a => ∑ c ∈ range (2 * T + 1), Qf T a c with hs
  have h2 : ∀ a, a < 2 * T + 1 → s a + s (pv T a) = 2 := by
    intro a ha
    have := qrel T (fun _ => 1) a ha
    simpa [hs] using this
  have halt : ∀ a, a < 2 * T + 1 → s a - 1 = (-1) ^ a * (s 0 - 1) := by
    intro a
    induction a with
    | zero => intro _; simp
    | succ a ih =>
      intro ha
      have e := h2 (a + 1) ha
      simp only [pv, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at e
      rw [pow_succ, mul_comm ((-1 : ℤ) ^ a) (-1), mul_assoc, ← ih (by omega)]; linarith
  have e0 := h2 0 (by omega)
  simp only [pv, if_true] at e0
  have eK := halt (2 * T) (by omega)
  rw [pow_mul] at eK; norm_num at eK
  have : s 0 = 1 := by linarith
  have := halt a ha
  rw [‹s 0 = 1›, sub_self, mul_zero] at this
  show s a = 1; linarith
end FourBlockIP.Prop12.Aux
namespace FourBlockIP.Prop12.Aux
open Finset FourBlockIP.FPT
abbrev KK (T : ℕ) : ℕ := 2 * T + 1
def Amat (T : ℕ) : Matrix (Fin (KK T * KK T + 1)) (Fin (KK T + KK T)) ℤ := fun r c =>
  if r.val < KK T * KK T then
    (if c.val < KK T then Qf T (r.val % KK T) c.val
      else if c.val = KK T + r.val % KK T then -1 else 0)
  else (if c.val < KK T then 1 else 0)
def Wx (T : ℕ) (w : Fin (KK T + KK T) → ℤ) (a : ℕ) : ℤ :=
  if h : a < KK T then w (Fin.castAdd (KK T) ⟨a, h⟩) else 0
def Wu (T : ℕ) (w : Fin (KK T + KK T) → ℤ) (a : ℕ) : ℤ :=
  if h : a < KK T then w (Fin.natAdd (KK T) ⟨a, h⟩) else 0
theorem KK_pos (T : ℕ) : 0 < KK T := by unfold KK; omega
theorem rowA (T : ℕ) (w : Fin (KK T + KK T) → ℤ) (r : Fin (KK T * KK T + 1))
    (hr : r.val < KK T * KK T) :
    ∑ c, Amat T r c * w c =
      (∑ a ∈ range (KK T), Qf T (r.val % KK T) a * Wx T w a) - Wu T w (r.val % KK T) := by
  have hi : r.val % KK T < KK T := Nat.mod_lt _ (KK_pos T)
  rw [Fin.sum_univ_add]
  have h1 : ∑ a : Fin (KK T), Amat T r (Fin.castAdd (KK T) a) * w (Fin.castAdd (KK T) a) =
      ∑ a ∈ range (KK T), Qf T (r.val % KK T) a * Wx T w a := by
    rw [← Fin.sum_univ_eq_sum_range (fun a => Qf T (r.val % KK T) a * Wx T w a)]
    apply sum_congr rfl
    intro a _
    simp only [Amat, Fin.coe_castAdd, hr, if_true, a.isLt, Wx, dif_pos]
  have h2 : ∑ a : Fin (KK T), Amat T r (Fin.natAdd (KK T) a) * w (Fin.natAdd (KK T) a) =
      - Wu T w (r.val % KK T) := by
    have : ∀ a : Fin (KK T), Amat T r (Fin.natAdd (KK T) a) * w (Fin.natAdd (KK T) a) =
        if a = ⟨r.val % KK T, hi⟩ then - w (Fin.natAdd (KK T) a) else 0 := by
      intro a
      simp only [Amat, Fin.coe_natAdd, hr, if_true]
      have : ¬ KK T + a.val < KK T := by omega
      rw [if_neg this]
      by_cases ha : a = ⟨r.val % KK T, hi⟩
      · rw [if_pos (by rw [ha]), if_pos ha]; ring
      · rw [if_neg (fun h => ha (Fin.ext (by simp at h ⊢; omega))), if_neg ha]; ring
    rw [sum_congr rfl (fun a _ => this a), sum_ite_eq' univ, if_pos (mem_univ _)]
    simp [Wu, hi]
  rw [h1, h2]; ring
theorem rowLast (T : ℕ) (w : Fin (KK T + KK T) → ℤ) (r : Fin (KK T * KK T + 1))
    (hr : ¬ r.val < KK T * KK T) :
    ∑ c, Amat T r c * w c = ∑ a ∈ range (KK T), Wx T w a := by
  rw [Fin.sum_univ_add, ← Fin.sum_univ_eq_sum_range (fun a => Wx T w a)]
  have h2 : ∑ a : Fin (KK T), Amat T r (Fin.natAdd (KK T) a) * w (Fin.natAdd (KK T) a) = 0 := by
    apply sum_eq_zero; intro a _
    simp only [Amat, Fin.coe_natAdd, hr, if_false]
    rw [if_neg (by omega)]; ring
  rw [h2, add_zero]
  apply sum_congr rfl; intro a _
  simp only [Amat, Fin.coe_castAdd, hr, if_false, a.isLt, if_true, one_mul, Wx, dif_pos]
def Pset (T : ℕ) (b : Fin (KK T * KK T + 1) → ℤ) : Set (Fin (KK T + KK T + (KK T * KK T + 1)) → ℝ) :=
  {y | (∀ j, 0 ≤ y j) ∧ ∀ r, (∑ c, (Amat T r c : ℝ) * y (Fin.castAdd (KK T * KK T + 1) c)) +
    y (Fin.natAdd (KK T + KK T) r) = b r}
theorem memP (T : ℕ) (b : Fin (KK T * KK T + 1) → ℤ) (n : ℕ) (hn : 0 < n)
    (z : Fin (KK T + KK T + (KK T * KK T + 1)) → ℤ) :
    castVec z ∈ (n : ℝ) • Pset T b ↔ (∀ j, 0 ≤ z j) ∧
      ∀ r, (∑ c, Amat T r c * z (Fin.castAdd (KK T * KK T + 1) c)) +
        z (Fin.natAdd (KK T + KK T) r) = n * b r := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hn'.ne']
  simp only [Pset, Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul, castVec]
  have e : ∀ r, ∑ c, (Amat T r c : ℝ) * ((n : ℝ)⁻¹ * (z (Fin.castAdd (KK T * KK T + 1) c) : ℝ)) +
      (n : ℝ)⁻¹ * (z (Fin.natAdd (KK T + KK T) r) : ℝ) =
      (n : ℝ)⁻¹ * (((∑ c, Amat T r c * z (Fin.castAdd (KK T * KK T + 1) c) +
        z (Fin.natAdd (KK T + KK T) r) : ℤ)) : ℝ) := by
    intro r; push_cast; rw [mul_add ((n : ℝ)⁻¹), Finset.mul_sum (s := univ) (a := (n : ℝ)⁻¹)]
    congr 1; apply sum_congr rfl; intro c _; ring
  simp only [e]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun j => ?_, fun r => ?_⟩
    · have := h1 j
      have : (0 : ℝ) ≤ z j := (mul_nonneg_iff_of_pos_left (inv_pos.mpr hn')).mp this
      exact_mod_cast this
    · have := h2 r
      field_simp at this
      exact_mod_cast this
  · rintro ⟨h1, h2⟩
    refine ⟨fun j => mul_nonneg (inv_nonneg.mpr hn'.le) (by exact_mod_cast h1 j), fun r => ?_⟩
    rw [h2 r]; push_cast; field_simp
end FourBlockIP.Prop12.Aux
namespace FourBlockIP.Prop12.Aux
open Finset FourBlockIP.FPT
def cost (T : ℕ) (t : ℤ) (z : Fin (KK T + KK T) → Bool) : ℤ :=
  ∑ r : Fin (KK T * KK T + 1),
    |(if r.val = KK T * KK T then t else 0) - ∑ c, Amat T r c * (if z c then 1 else 0)|
def hv (T : ℕ) (t : ℤ) : ℤ := Finset.univ.inf' Finset.univ_nonempty (cost T t)
def lastRow (T : ℕ) : Fin (KK T * KK T + 1) := ⟨KK T * KK T, by omega⟩
theorem single_last (T : ℕ) (f : Fin (KK T * KK T + 1) → ℤ)
    (h : ∀ r, r.val < KK T * KK T → f r = 0) : ∑ r, f r = f (lastRow T) := by
  rw [sum_eq_single (lastRow T)]
  · intro r _ hr; apply h; have := r.isLt
    have : r.val ≠ KK T * KK T := fun e => hr (Fin.ext e)
    omega
  · simp
theorem cost_const (T : ℕ) (t : ℤ) (bit : Bool) :
    cost T t (fun _ => bit) = |t - (if bit then (KK T : ℤ) else 0)| := by
  unfold cost
  rw [single_last]
  · simp only [lastRow, if_true]
    rw [rowLast T _ _ (by simp [lastRow])]
    simp only [Wx]
    rw [sum_congr rfl (fun a ha => dif_pos (mem_range.mp ha))]
    cases bit <;> simp
  · intro r hr
    have hr' : r.val ≠ KK T * KK T := by omega
    simp only [hr', if_false, zero_sub, abs_neg, abs_eq_zero]
    rw [rowA T _ r hr]
    have hi : r.val % KK T < KK T := Nat.mod_lt _ (KK_pos T)
    simp only [Wx, Wu, hi, dif_pos]
    rw [sum_congr rfl (fun a ha => by rw [dif_pos (mem_range.mp ha)])]
    cases bit
    · simp
    · simp only [if_true, mul_one]; rw [rowsum T _ hi]; ring
theorem cost_lower (T : ℕ) (z : Fin (KK T + KK T) → Bool) : (T : ℤ) ≤ cost T T z := by
  set w : Fin (KK T + KK T) → ℤ := fun c => if z c then 1 else 0 with hw
  have hwb : ∀ c, w c = 0 ∨ w c = 1 := by intro c; simp only [hw]; split_ifs <;> simp
  have hnn : ∀ r : Fin (KK T * KK T + 1), 0 ≤
      |(if r.val = KK T * KK T then (T : ℤ) else 0) - ∑ c, Amat T r c * w c| := fun r => abs_nonneg _
  by_cases hQ : ∀ a, a < KK T → ∑ c ∈ range (KK T), Qf T a c * Wx T w c = Wu T w a
  · have hk := key T (Wx T w) (Wu T w)
      (fun a ha => by simp only [Wx, dif_pos ha]; exact hwb _)
      (fun a ha => by simp only [Wu, dif_pos ha]; exact hwb _) hQ
    have hlast : cost T T z ≥ |(T : ℤ) - ∑ a ∈ range (KK T), Wx T w a| := by
      unfold cost
      have := single_le_sum (f := fun r : Fin (KK T * KK T + 1) =>
        |(if r.val = KK T * KK T then (T : ℤ) else 0) - ∑ c, Amat T r c * w c|)
        (fun r _ => hnn r) (mem_univ (lastRow T))
      simp only [lastRow, if_true] at this
      rw [rowLast T w _ (by simp)] at this
      exact this
    have hsum : ∑ a ∈ range (KK T), Wx T w a = KK T * Wx T w 0 := by
      rw [sum_congr rfl (fun a ha => hk.2 a (mem_range.mp ha)), sum_const, card_range, nsmul_eq_mul]
    rw [hsum] at hlast
    have h0 : Wx T w 0 = 0 ∨ Wx T w 0 = 1 := by
      simp only [Wx, dif_pos (KK_pos T)]; exact hwb _
    rcases h0 with h0 | h0 <;> rw [h0] at hlast <;> simp only [KK] at hlast <;> push_cast at hlast
    · simp at hlast; linarith
    · rw [abs_of_neg (by linarith)] at hlast; linarith
  · push Not at hQ
    obtain ⟨a, ha, hne⟩ := hQ
    let emb : Fin (KK T) ↪ Fin (KK T * KK T + 1) := ⟨fun q => ⟨q.val * KK T + a, by
        have := q.isLt; nlinarith⟩, by
        intro q q' e; simp only [Fin.mk.injEq] at e
        exact Fin.ext (by nlinarith [KK_pos T])⟩
    have hrow : ∀ q : Fin (KK T), 1 ≤
        |(if (emb q).val = KK T * KK T then (T : ℤ) else 0) - ∑ c, Amat T (emb q) c * w c| := by
      intro q
      have hlt : (emb q).val < KK T * KK T := by
        show q.val * KK T + a < KK T * KK T; have := q.isLt; nlinarith
      have hmod : (emb q).val % KK T = a := by
        show (q.val * KK T + a) % KK T = a
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
      rw [if_neg (by omega), rowA T w _ hlt, hmod, zero_sub, abs_neg]
      exact Int.one_le_abs (sub_ne_zero.mpr hne)
    calc (T : ℤ) ≤ ∑ q : Fin (KK T), (1 : ℤ) := by simp [KK]; omega
      _ ≤ ∑ q : Fin (KK T), |(if (emb q).val = KK T * KK T then (T : ℤ) else 0) -
            ∑ c, Amat T (emb q) c * w c| := sum_le_sum (fun q _ => hrow q)
      _ = ∑ r ∈ univ.map emb, |(if r.val = KK T * KK T then (T : ℤ) else 0) -
            ∑ c, Amat T r c * w c| := by rw [sum_map]
      _ ≤ cost T T z := by
          unfold cost
          exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun r _ _ => hnn r)
theorem bullet3 (T : ℕ) (M : ℕ) (hM : 1 ≤ M) (hMT : M ≤ T) :
    hv T ((T : ℤ) - M) + hv T ((T : ℤ) + M) < 2 * hv T T := by
  have h1 : hv T ((T : ℤ) - M) ≤ (T : ℤ) - M := by
    have := inf'_le (cost T ((T : ℤ) - M)) (mem_univ (fun _ => false))
    rw [cost_const] at this; simp only [Bool.false_eq_true, if_false, sub_zero] at this
    rw [abs_of_nonneg (by omega)] at this; unfold hv; exact this
  have h2 : hv T ((T : ℤ) + M) ≤ (T : ℤ) + 1 - M := by
    have := inf'_le (cost T ((T : ℤ) + M)) (mem_univ (fun _ => true))
    rw [cost_const] at this; simp only [if_true, KK] at this; push_cast at this
    rw [abs_of_nonpos (by omega)] at this; unfold hv; linarith
  have h3 : (T : ℤ) ≤ hv T T := le_inf' _ _ (fun z _ => cost_lower T z)
  linarith
def bstar (T : ℕ) : Fin (KK T * KK T + 1) → ℤ := fun r => if r.val = KK T * KK T then 1 else 0
theorem bullet2 (T : ℕ) (M : ℕ) (hM : 1 ≤ M) (hMT : M ≤ T) :
    ¬ HasIDP ((M : ℝ) • Pset T (bstar T)) := by
  intro hI
  have hK := KK_pos T
  set ystar : Fin (KK T + KK T + (KK T * KK T + 1)) → ℤ := fun j =>
    if j.val < KK T + KK T then 1
    else if j.val = KK T + KK T + KK T * KK T then ((KK T : ℤ) * M - KK T) else 0 with hy
  have hyc : ∀ c : Fin (KK T + KK T), ystar (Fin.castAdd (KK T * KK T + 1) c) = 1 := by
    intro c; simp [hy, c.isLt]
  have hys : ∀ r : Fin (KK T * KK T + 1), ystar (Fin.natAdd (KK T + KK T) r) =
      if r.val = KK T * KK T then ((KK T : ℤ) * M - KK T) else 0 := by
    intro r
    simp only [hy, Fin.coe_natAdd]
    rw [if_neg (by omega)]
    by_cases h : r.val = KK T * KK T
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h]
  have w1sum : ∀ r : Fin (KK T * KK T + 1),
      ∑ c, Amat T r c * ystar (Fin.castAdd (KK T * KK T + 1) c) =
        if r.val < KK T * KK T then 0 else (KK T : ℤ) := by
    intro r
    rw [sum_congr rfl (fun c _ => by rw [hyc c])]
    split_ifs with hr
    · rw [rowA T _ r hr]
      have hi : r.val % KK T < KK T := Nat.mod_lt _ hK
      simp only [Wx, Wu, hi, dif_pos]
      rw [sum_congr rfl (fun a ha => by rw [dif_pos (mem_range.mp ha)])]
      simp only [mul_one]; rw [rowsum T _ hi]; ring
    · rw [rowLast T _ r hr]
      rw [sum_congr rfl (fun a ha => by simp only [Wx]; rw [dif_pos (mem_range.mp ha)])]
      simp
  have hmem : castVec ystar ∈ (KK T : ℝ) • ((M : ℝ) • Pset T (bstar T)) := by
    rw [smul_smul, show (KK T : ℝ) * (M : ℝ) = ((KK T * M : ℕ) : ℝ) by push_cast; ring,
      memP T (bstar T) _ (Nat.mul_pos hK hM)]
    refine ⟨fun j => ?_, fun r => ?_⟩
    · simp only [hy]; split_ifs
      · norm_num
      · have : (KK T : ℤ) ≤ (KK T : ℤ) * M := by
          have : (1 : ℤ) ≤ M := by exact_mod_cast hM
          nlinarith
        linarith
      · exact le_refl 0
    · rw [w1sum, hys]
      simp only [bstar]
      by_cases hr : r.val < KK T * KK T
      · rw [if_pos hr, if_neg (by omega), if_neg (by omega)]; simp
      · have : r.val = KK T * KK T := by have := r.isLt; omega
        rw [if_neg hr, if_pos this, if_pos this]; push_cast; ring
  obtain ⟨xs, hxs, hsum⟩ := hI (KK T) ystar hmem
  have hp : ∀ j, (∀ q, 0 ≤ xs j q) ∧ ∀ r, (∑ c, Amat T r c * xs j (Fin.castAdd (KK T * KK T + 1) c)) +
      xs j (Fin.natAdd (KK T + KK T) r) = M * bstar T r :=
    fun j => (memP T (bstar T) M hM (xs j)).mp (hxs j)
  have hle : ∀ j q, xs j q ≤ ystar q := by
    intro j q
    have e := congrFun hsum q
    simp only [Finset.sum_apply] at e
    rw [e]
    exact single_le_sum (f := fun j => xs j q) (fun j _ => (hp j).1 q) (mem_univ j)
  have piece : ∀ j, ∀ a, a < KK T →
      Wx T (fun c => xs j (Fin.castAdd (KK T * KK T + 1) c)) a =
        Wx T (fun c => xs j (Fin.castAdd (KK T * KK T + 1) c)) 0 := by
    intro j
    set w : Fin (KK T + KK T) → ℤ := fun c => xs j (Fin.castAdd (KK T * KK T + 1) c) with hw
    have hwb : ∀ c, w c = 0 ∨ w c = 1 := by
      intro c
      have h1 := (hp j).1 (Fin.castAdd (KK T * KK T + 1) c)
      have h2 := hle j (Fin.castAdd (KK T * KK T + 1) c)
      rw [hyc] at h2
      simp only [hw]; omega
    have hQ : ∀ a, a < KK T → ∑ c ∈ range (KK T), Qf T a c * Wx T w c = Wu T w a := by
      intro a ha
      have har : a < KK T * KK T + 1 := by nlinarith
      have hr : a < KK T * KK T := by nlinarith
      have e := (hp j).2 ⟨a, har⟩
      have hs0 : xs j (Fin.natAdd (KK T + KK T) ⟨a, har⟩) = 0 := by
        have h1 := (hp j).1 (Fin.natAdd (KK T + KK T) ⟨a, har⟩)
        have h2 := hle j (Fin.natAdd (KK T + KK T) ⟨a, har⟩)
        rw [hys] at h2; simp only at h2; rw [if_neg (by omega)] at h2; omega
      rw [hs0, add_zero, rowA T _ _ hr] at e
      simp only [bstar] at e
      rw [if_neg (show ¬ a = KK T * KK T by omega), mul_zero, Nat.mod_eq_of_lt ha] at e
      linarith
    exact (key T (Wx T w) (Wu T w)
      (fun a ha => by simp only [Wx, dif_pos ha]; exact hwb _)
      (fun a ha => by simp only [Wu, dif_pos ha]; exact hwb _) hQ).2
  have hx0 : ∃ j, xs j (Fin.castAdd (KK T * KK T + 1) (Fin.castAdd (KK T) ⟨0, hK⟩)) = 1 := by
    by_contra hcon
    push Not at hcon
    have e := congrFun hsum (Fin.castAdd (KK T * KK T + 1) (Fin.castAdd (KK T) ⟨0, hK⟩))
    simp only [Finset.sum_apply] at e
    rw [hyc] at e
    have : ∑ j, xs j (Fin.castAdd (KK T * KK T + 1) (Fin.castAdd (KK T) ⟨0, hK⟩)) = 0 := by
      apply sum_eq_zero; intro j _
      have h1 := (hp j).1 (Fin.castAdd (KK T * KK T + 1) (Fin.castAdd (KK T) ⟨0, hK⟩))
      have h2 := hle j (Fin.castAdd (KK T * KK T + 1) (Fin.castAdd (KK T) ⟨0, hK⟩))
      rw [hyc] at h2
      have h3 := hcon j
      omega
    rw [this] at e; exact absurd e (by norm_num)
  obtain ⟨j0, hj0⟩ := hx0
  have e := (hp j0).2 (lastRow T)
  rw [rowLast T _ _ (by simp [lastRow])] at e
  have hconst := piece j0
  have hW0 : Wx T (fun c => xs j0 (Fin.castAdd (KK T * KK T + 1) c)) 0 = 1 := by
    simp only [Wx, dif_pos hK]; exact hj0
  rw [sum_congr rfl (fun a ha => by rw [hconst a (mem_range.mp ha), hW0])] at e
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one, bstar, lastRow, if_true] at e
  have hs := (hp j0).1 (Fin.natAdd (KK T + KK T) (lastRow T))
  simp only [lastRow] at hs
  have : (KK T : ℤ) ≤ M := by linarith
  have : KK T ≤ M := by exact_mod_cast this
  simp only [KK] at this; omega
end FourBlockIP.Prop12.Aux
open FourBlockIP.FPT
theorem solution (T : ℕ) (hT : 1 ≤ T) :
    let K := 2 * T + 1
    let A : Matrix (Fin (K * K + 1)) (Fin (K + K)) ℤ := fun r c =>
      if r.val < K * K then
        (if c.val < K then
          (if c.val ≤ r.val % K then (-1) ^ (r.val % K - c.val)
            else (-1) ^ (r.val % K + K - c.val))
        else if c.val = K + r.val % K then -1 else 0)
      else (if c.val < K then 1 else 0)
    let P : (Fin (K * K + 1) → ℤ) → Set (Fin (K + K + (K * K + 1)) → ℝ) := fun b =>
      {y | (∀ j, 0 ≤ y j) ∧ ∀ r, (∑ c, (A r c : ℝ) * y (Fin.castAdd (K * K + 1) c)) +
        y (Fin.natAdd (K + K) r) = b r}
    let bstar : Fin (K * K + 1) → ℤ := fun r => if r.val = K * K then 1 else 0
    let h : ℤ → ℤ := fun t => Finset.univ.inf' Finset.univ_nonempty
      (fun z : Fin (K + K) → Bool =>
        ∑ r, |(if r.val = K * K then t else 0) - ∑ c, A r c * (if z c then 1 else 0)|)
    (∀ M : ℕ, 1 ≤ M → M ≤ T → ¬ HasIDP ((M : ℝ) • P bstar)) ∧
    (∀ M : ℕ, 1 ≤ M → M ≤ T → h ((T : ℤ) - M) + h ((T : ℤ) + M) < 2 * h T) := by
  intro K A P bstar h
  exact ⟨fun M h1 h2 => FourBlockIP.Prop12.Aux.bullet2 T M h1 h2,
    fun M h1 h2 => FourBlockIP.Prop12.Aux.bullet3 T M h1 h2⟩
