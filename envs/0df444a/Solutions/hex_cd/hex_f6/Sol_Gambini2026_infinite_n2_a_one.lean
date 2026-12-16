-- Prove2me | solution 1 for Gambini2026.infinite_n2_a_one
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T17:39:58.450349+00:00
-- url     : https://prove2.me/submissions/647c7a1e-7f63-4992-96ca-bb8180c5a887

import Definitions.hex_de.hex_ec.Def_Gambini2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

namespace Gambini2026

/-- `eS j r` is the `r`-th elementary symmetric value of `0, 1, …, j - 1`
(the coefficient of `t^r` in `∏_{i<j} (1 + i t)`). -/
def eS : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | j + 1, r + 1 => eS j (r + 1) + j * eS j r

theorem eS_eq_zero_of_lt : ∀ {j r : ℕ}, j < r → eS j r = 0
  | 0, 0, h => absurd h (lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | j + 1, r + 1, h => by
    simp only [eS, eS_eq_zero_of_lt (by omega : j < r + 1), eS_eq_zero_of_lt (by omega : j < r),
      mul_zero, add_zero]

theorem eS_zero_right : ∀ j, eS j 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

theorem stirlingFirst_eq_eS (j : ℕ) : ∀ r, r ≤ j → Nat.stirlingFirst j (j - r) = eS j r := by
  induction j with
  | zero =>
    intro r h
    obtain rfl : r = 0 := by omega
    rfl
  | succ j ih =>
    intro r h
    rcases r with _ | r
    · simp [eS, Nat.stirlingFirst_self]
    rw [eS]
    rcases Nat.lt_or_ge r j with hr | hr
    · obtain ⟨m, hm⟩ : ∃ m, j - r = m + 1 := ⟨j - r - 1, by omega⟩
      have h1 : j + 1 - (r + 1) = m + 1 := by omega
      rw [h1, Nat.stirlingFirst_succ_succ, ← hm, ih r (by omega)]
      have h2 : m = j - (r + 1) := by omega
      rw [h2, ih (r + 1) (by omega)]
      ring
    · obtain rfl : r = j := by omega
      rw [Nat.sub_self, eS_eq_zero_of_lt (by omega : r < r + 1), Nat.stirlingFirst_succ_zero]
      rcases r with _ | r
      · rfl
      · rw [← ih (r + 1) le_rfl, Nat.sub_self, Nat.stirlingFirst_succ_zero]
        simp

/-- One step of the recurrence `e_r ← e_r + j e_{r-1}` modulo `M`. -/
def eStep (M j : ℕ) (l : List ℕ) : List ℕ :=
  List.zipWith (fun a b => (a + j * b) % M) l (0 :: l)

/-- The residues of `e_0, …, e_k` of `∏_{i<j} (1 + i t)` modulo `M`. -/
def eL (M k : ℕ) : ℕ → List ℕ
  | 0 => (1 % M) :: List.replicate k 0
  | j + 1 => eStep M j (eL M k j)

theorem eL_length (M k : ℕ) : ∀ j, (eL M k j).length = k + 1
  | 0 => by simp [eL]
  | j + 1 => by simp [eL, eStep, eL_length M k j]

theorem eL_get (M k : ℕ) : ∀ j r, r ≤ k → (eL M k j)[r]? = some (eS j r % M)
  | 0, r, hr => by
    rcases r with _ | r
    · simp [eL, eS]
    · simp [eL, eS, List.getElem?_replicate]
      omega
  | j + 1, r, hr => by
    have hl := eL_length M k j
    simp only [eL, eStep, List.getElem?_zipWith]
    rcases r with _ | r
    · rw [eL_get M k j 0 hr]
      simp [eS, eS_zero_right]
    · rw [eL_get M k j (r + 1) hr, List.getElem?_cons_succ, eL_get M k j r (by omega)]
      simp only [Option.some.injEq, eS]
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      simp [Nat.add_mod, Nat.mul_mod]

theorem stirling_mod (M N k : ℕ) (hk : k ≤ N) :
    (eL M k N)[k]? = some (Nat.stirlingFirst N (N - k) % M) := by
  rw [eL_get M k N k le_rfl, stirlingFirst_eq_eS N k hk]

/-- Reading off an exact valuation from a residue modulo `p^(v+1)`. -/
theorem padicValNat_of_mod (p : ℕ) [Fact p.Prime] (x v c : ℕ)
    (hx : x % p ^ (v + 1) = c * p ^ v) (hc : ¬ p ∣ c) : padicValNat p x = v := by
  have hp := (Fact.out : p.Prime)
  have hdecomp : x = p ^ v * (p * (x / p ^ (v + 1)) + c) := by
    have := Nat.div_add_mod x (p ^ (v + 1))
    rw [hx, pow_succ] at this
    rw [pow_succ] at *
    nlinarith [this]
  have hc0 : c ≠ 0 := by rintro rfl; exact hc (dvd_zero p)
  have hx0 : x ≠ 0 := by
    rw [hdecomp]
    exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) (by positivity)
  apply le_antisymm
  · by_contra hlt
    have : p ^ (v + 1) ∣ x := (padicValNat_dvd_iff_le hx0).2 (by omega)
    rw [hdecomp, pow_succ] at this
    have h2 := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos v) this
    exact hc ((Nat.dvd_add_right (dvd_mul_right p _)).1 h2)
  · exact (padicValNat_dvd_iff_le hx0).1 ⟨_, hdecomp⟩

/-- Binomial coefficient through factorials (fast in the kernel). -/
theorem stir_val (p : ℕ) [Fact p.Prime] (N k v c : ℕ) (hk : k ≤ N)
    (h : (eL (p ^ (v + 1)) k N)[k]? = some (c * p ^ v)) (hc : ¬ p ∣ c) :
    padicValNat p (Nat.stirlingFirst N (N - k)) = v := by
  rw [stirling_mod _ N k hk, Option.some.injEq] at h
  exact padicValNat_of_mod p _ v c h hc

set_option maxRecDepth 100000 in
theorem res1369 : (eL (37 ^ (4 + 1)) 284 1369)[284]? = some (25 * 37 ^ 4) := by
  decide +kernel

theorem infinite_n2_a_one_arch : padicValNat 37 (Nat.stirlingFirst 1369 1085) = 4 := by
  have : Fact (Nat.Prime 37) := ⟨by norm_num⟩
  exact stir_val 37 1369 284 4 25 (by norm_num) res1369 (by decide)

end Gambini2026



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Gambini2026 in
theorem solution : padicValNat 37 (Nat.stirlingFirst 1369 1085) = 4 := by
  apply Gambini2026.infinite_n2_a_one_arch <;> assumption
