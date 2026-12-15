-- Prove2me | solution 1 for XYSort.shifted_prefix_scale
-- status  : ACCEPTED   (prove)
-- author  : @orz
-- created : 2026-12-15T21:02:34.120862+00:00
-- url     : https://prove2.me/submissions/65eabc84-a94d-4f95-a86f-57d9e443af7d

import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Insert

namespace XYSort

def prefixBits (D t a : ℕ) := a / 2^(D-t)
def lcp (D a b : ℕ) := Nat.findGreatest (fun t => prefixBits D t a = prefixBits D t b) D
def thirdShift (D : ℕ) := 2^D / 3

theorem prefixBits_mono (D t : ℕ) : Monotone (prefixBits D t) :=
  fun _ _ h => Nat.div_le_div_right h

theorem prefixBits_shorten {D r t a b : ℕ} (hrt : r ≤ t) (ht : t ≤ D)
    (eq : prefixBits D t a = prefixBits D t b) : prefixBits D r a = prefixBits D r b := by
  unfold prefixBits at *
  rw [show D-r = (D-t)+(t-r) by omega,Nat.pow_add,← Nat.div_div_eq_div_mul,
    ← Nat.div_div_eq_div_mul,eq]

theorem lcp_le (D a b : ℕ) : lcp D a b ≤ D := Nat.findGreatest_le D

theorem lcp_eq {D a b : ℕ} (ha : a < 2^D) (hb : b < 2^D) :
    prefixBits D (lcp D a b) a = prefixBits D (lcp D a b) b := by
  apply Nat.findGreatest_spec (P := fun t => prefixBits D t a = prefixBits D t b) (Nat.zero_le D)
  simp [prefixBits,Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hb]

theorem le_lcp {D t a b : ℕ} (ht : t ≤ D) (eq : prefixBits D t a = prefixBits D t b) :
    t ≤ lcp D a b :=
  Nat.le_findGreatest (P := fun t => prefixBits D t a = prefixBits D t b) ht eq

theorem shifted_fits {d a : ℕ} (ha : a < 2^d) : a + thirdShift (d+3) < 2^(d+3) := by
  unfold thirdShift
  rw [Nat.pow_add]
  omega

private theorem pow_two_mod_three (n : ℕ) : ∃ k : ℕ, 2^n = 3*k+1 ∨ 2^n = 3*k+2 := by
  induction n with
  | zero => exact ⟨0,Or.inl rfl⟩
  | succ n ih =>
    obtain ⟨k,h|h⟩ := ih
    · exact ⟨2*k,Or.inr (by rw [Nat.pow_succ,h]; omega)⟩
    · exact ⟨2*k+1,Or.inl (by rw [Nat.pow_succ,h]; omega)⟩

/-- At every dyadic width w ≥ 8, the shifted boundaries are separated from
the original boundaries by at least w/4 in both directions. -/
private theorem shift_separation {D u : ℕ} (hu : u ≤ D) (hw : 8 ≤ 2^u) :
    let w := 2^u
    let s := thirdShift D
    ∃ k : ℕ, 4*(k*w) + w ≤ 4*s ∧ 4*s + w ≤ 4*(k*w+w) := by
  dsimp only [thirdShift]
  obtain ⟨k,hk⟩ := pow_two_mod_three (D-u)
  have eq : 2^D = 2^(D-u) * 2^u := by rw [← Nat.pow_add,Nat.sub_add_cancel hu]
  refine ⟨k,?_⟩
  rcases hk with h|h <;> rw [h,Nat.add_mul,Nat.mul_assoc] at eq <;> omega

private theorem common_interval {D u a b : ℕ} (hu : u ≤ D) (hw : 8 ≤ 2^u)
    (hab : a < b) (hd : 4*(b-a) < 2^u) :
    a / 2^u = b / 2^u ∨ (a + thirdShift D) / 2^u = (b + thirdShift D) / 2^u := by
  let w := 2^u
  let s := thirdShift D
  let m := b / w
  obtain ⟨k,hlo,hhi⟩ := shift_separation hu hw
  change 4*(k*w)+w ≤ 4*s at hlo
  change 4*s+w ≤ 4*(k*w+w) at hhi
  have hmono : a / w ≤ b / w := Nat.div_le_div_right hab.le
  rcases hmono.eq_or_lt with h|h
  · exact Or.inl h
  right
  have ha : a < m * w := (Nat.div_lt_iff_lt_mul (by omega : 0 < w)).mp h
  have hb : m * w ≤ b := Nat.div_mul_le_self _ _
  have ha' : (m+k) * w ≤ a+s := by rw [Nat.add_mul]; omega
  have hb' : b+s < (m+k+1) * w := by rw [Nat.succ_mul,Nat.add_mul]; omega
  exact (Nat.div_eq_of_lt_le ha' (by omega : a+s < (m+k+1)*w)).trans
    (Nat.div_eq_of_lt_le (by omega : (m+k)*w ≤ b+s) hb').symm

theorem log_gap_lt {D t a b : ℕ} (hab : a < b)
    (eq : prefixBits D t a = prefixBits D t b) :
    Nat.log 2 (b-a) < D-t := by
  apply Nat.log_lt_of_lt_pow (by omega)
  let w := 2^(D-t)
  have hm := Nat.div_mul_le_self a w
  have hu := Nat.lt_div_mul_add (a := b) (b := w) (Nat.pow_pos (by decide))
  change a / w = b / w at eq
  rw [eq] at hm
  omega


/-- Equation (5). Use the longer of the two common prefixes. The width of
its dyadic interval determines the true scale up to three possibilities. -/
theorem prefix_scale {d a b : ℕ} (hab : a < b) (hb : b < 2^d) :
    let D := d+3
    let s := thirdShift D
    let t := max (lcp D a b) (lcp D (a+s) (b+s))
    let h := Nat.log 2 (b-a)
    a+s < 2^D ∧ b+s < 2^D ∧ D-t ∈ ({h+1,h+2,h+3} : Finset ℕ) := by
  intro D s t h
  have ha' : a+s < 2^D := shifted_fits (hab.trans hb)
  have hb' : b+s < 2^D := shifted_fits hb
  refine ⟨ha',hb',?_⟩
  have hu : h+3 ≤ D := by
    have : h < d := Nat.log_lt_of_lt_pow (by omega : b-a ≠ 0) (by omega)
    omega
  have hd : 4*(b-a) < 2^(h+3) := by
    have ht : b-a < 2^(h+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [Nat.pow_add] at ht ⊢
    omega
  have hw : 8 ≤ 2^(h+3) := by
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ h+3 by omega)
  have ht : D - (h+3) ≤ t := by
    have e : D - (D - (h+3)) = h+3 := by omega
    rcases common_interval hu hw hab hd with eq|eq
    · apply le_trans _ (le_max_left _ _)
      exact le_lcp (Nat.sub_le _ _) (by simpa only [prefixBits,e] using eq)
    · apply le_trans _ (le_max_right _ _)
      exact le_lcp (Nat.sub_le _ _) (by simpa only [prefixBits,e] using eq)
  have lo : h < D - lcp D a b :=
    log_gap_lt hab (lcp_eq (by omega) (by omega))
  have ls : h < D - lcp D (a+s) (b+s) := by
    simpa only [Nat.add_sub_add_right] using
      log_gap_lt (Nat.add_lt_add_right hab s) (lcp_eq ha' hb')
  simp only [Finset.mem_insert,Finset.mem_singleton]
  omega

end XYSort

theorem solution {d a b : ℕ} (hab : a < b) (hb : b < 2^d) :
    let D := d+3
    let s := 2^D / 3
    let lcp := fun x y : ℕ => Nat.findGreatest (fun t => x / 2^(D-t) = y / 2^(D-t)) D
    let t := max (lcp a b) (lcp (a+s) (b+s))
    let h := Nat.log 2 (b-a)
    a+s < 2^D ∧ b+s < 2^D ∧ D-t ∈ ({h+1,h+2,h+3} : Finset ℕ) := by
  exact XYSort.prefix_scale hab hb
