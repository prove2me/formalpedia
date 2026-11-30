-- Prove2me | solution 1 for FrozenGapBinary.mask_constant_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-29T03:06:36.547158+00:00
-- url     : https://prove2.me/submissions/53fece7a-dc3a-4734-a595-ee891eaae8f4

import Mathlib

/-!
# The binary joint-carry lemma

Let `A ≥ 1`, `D ≥ 2` be coprime naturals, `h ≥ 1`, and weights `w_i = A^(h-1-i) D^i`
(`0 ≤ i < h`), with `S = Σ_i w_i`. For a binary mask `v` put `T = Σ_{i : v_i} w_i`. Main result
(`mask_constant_of_dvd`): if `S ∣ c T` and `gcd(c, S) < D`, the mask is constant.

Proof. Let `g = gcd(c, S)`, `S = g S'`, `c = g c'` with `c'`, `S'` coprime. Then `S' ∣ T`, say
`T = S' k`, so `g T = k S`, and `T ≤ S` gives `k ≤ g < D`. Modulo `D` only the `i = 0` terms
survive: `S ≡ A^(h-1)` and `T ≡ [v₀] A^(h-1)`. As `A` is a unit modulo `D`, `k ≡ g [v₀] (mod D)`,
and both sides lie in `[0, D)`, so `k = g [v₀]`. Hence `T = 0` or `T = S`; since every weight is
positive, the mask is constant.

This is the binary case of the rotation-carry argument for balanced itineraries, following
Mahler (rStation 4, v1) and K. Knight, "Collatz high cycles do not exist", Discrete
Mathematics (2026).
-/

namespace FrozenGapBinary

/-- **Binary joint-carry lemma.** -/
theorem mask_constant_of_dvd (A D h c : ℕ) (hA : 0 < A) (hD : 1 < D) (hAD : Nat.Coprime A D)
    (hh : 0 < h) (v : Fin h → Bool)
    (hsmall : Nat.gcd c (∑ i : Fin h, A ^ (h - 1 - i.val) * D ^ i.val) < D)
    (hdiv : (∑ i : Fin h, A ^ (h - 1 - i.val) * D ^ i.val) ∣
      c * ∑ i : Fin h, (if v i then A ^ (h - 1 - i.val) * D ^ i.val else 0)) :
    ∀ i j : Fin h, v i = v j := by
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  have hw : ∀ i : Fin (h' + 1), 0 < A ^ (h' + 1 - 1 - i.val) * D ^ i.val := fun i => by
    have : 0 < D := by omega
    positivity
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i : Fin (h' + 1), A ^ (h' + 1 - 1 - i.val) * D ^ i.val :=
    ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ i : Fin (h' + 1),
      (if v i then A ^ (h' + 1 - 1 - i.val) * D ^ i.val else 0) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = ∑ i : Fin (h' + 1),
      (if v i then 0 else A ^ (h' + 1 - 1 - i.val) * D ^ i.val) := ⟨_, rfl⟩
  rw [← hS, ← hT] at hdiv
  rw [← hS] at hsmall
  have hSTF : S = T + F := by
    rw [hS, hT, hF, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases v i
    · rw [if_neg (by decide), if_neg (by decide), zero_add]
    · rw [if_pos rfl, if_pos rfl, add_zero]
  have hSpos : 0 < S := by
    rw [hS]
    exact Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  -- `T = 0` forces the mask to be `false`, `F = 0` forces it to be `true`
  have hT0 : T = 0 → ∀ i, v i = false := by
    intro h0 i
    by_contra hvi
    rw [Bool.not_eq_false] at hvi
    have hle : (if v i then A ^ (h' + 1 - 1 - i.val) * D ^ i.val else 0) ≤ T := by
      rw [hT]
      exact Finset.single_le_sum (f := fun i => if v i then A ^ (h' + 1 - 1 - i.val) * D ^ i.val
        else 0) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [if_pos hvi] at hle
    have := hw i
    omega
  have hF0 : F = 0 → ∀ i, v i = true := by
    intro h0 i
    by_contra hvi
    rw [Bool.not_eq_true] at hvi
    have hle : (if v i then 0 else A ^ (h' + 1 - 1 - i.val) * D ^ i.val) ≤ F := by
      rw [hF]
      exact Finset.single_le_sum (f := fun i => if v i then 0 else A ^ (h' + 1 - 1 - i.val) *
        D ^ i.val) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [if_neg (by rw [hvi]; decide)] at hle
    have := hw i
    omega
  -- the gcd and the quotient `k`
  obtain ⟨g, hg⟩ : ∃ g, g = Nat.gcd c S := ⟨_, rfl⟩
  have hgpos : 0 < g := by rw [hg]; exact Nat.gcd_pos_of_pos_right _ hSpos
  have hgD : g < D := by rw [hg]; exact hsmall
  have hcop0 := Nat.coprime_div_gcd_div_gcd (m := c) (n := S) (by rw [← hg]; exact hgpos)
  obtain ⟨S', hS'⟩ : g ∣ S := by rw [hg]; exact Nat.gcd_dvd_right c S
  obtain ⟨c', hc'⟩ : g ∣ c := by rw [hg]; exact Nat.gcd_dvd_left c S
  rw [← hg] at hcop0
  have hcop : Nat.Coprime c' S' := by
    have e1 : c / g = c' := by rw [hc', Nat.mul_div_cancel_left _ hgpos]
    have e2 : S / g = S' := by rw [hS', Nat.mul_div_cancel_left _ hgpos]
    rw [e1, e2] at hcop0
    exact hcop0
  have hS'T : S' ∣ T := by
    have h1 : g * S' ∣ g * (c' * T) := by
      rw [← hS', ← mul_assoc, ← hc']
      exact hdiv
    exact hcop.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hgpos h1)
  obtain ⟨k, hk⟩ := hS'T
  have hS'pos : 0 < S' := by
    rcases Nat.eq_zero_or_pos S' with h0 | h0
    · rw [h0, mul_zero] at hS'; omega
    · exact h0
  have hkg : k ≤ g := by
    have h1 : S' * k ≤ S' * g := by rw [← hk, mul_comm S' g, ← hS', hSTF]; omega
    exact Nat.le_of_mul_le_mul_left h1 hS'pos
  have hgT : g * T = k * S := by rw [hk, hS']; ring
  -- reduction modulo `D`
  have hS₁ : ∃ S₁, S = A ^ h' + D * S₁ := by
    refine ⟨∑ i : Fin h', A ^ (h' - 1 - i.val) * D ^ i.val, ?_⟩
    rw [hS, Fin.sum_univ_succ, Finset.mul_sum]
    congr 1
    · simp
    · apply Finset.sum_congr rfl
      intro i _
      rw [Fin.val_succ, show h' + 1 - 1 - (i.val + 1) = h' - 1 - i.val by omega, pow_succ]
      ring
  have hT₁ : ∃ T₁, T = (if v 0 then A ^ h' else 0) + D * T₁ := by
    refine ⟨∑ i : Fin h', (if v i.succ then A ^ (h' - 1 - i.val) * D ^ i.val else 0), ?_⟩
    rw [hT, Fin.sum_univ_succ, Finset.mul_sum]
    congr 1
    · simp
    · apply Finset.sum_congr rfl
      intro i _
      rw [Fin.val_succ, show h' + 1 - 1 - (i.val + 1) = h' - 1 - i.val by omega, pow_succ]
      split_ifs
      · ring
      · ring
  obtain ⟨S₁, hS₁⟩ := hS₁
  obtain ⟨T₁, hT₁⟩ := hT₁
  have hcopZ : IsCoprime (D : ℤ) ((A : ℤ) ^ h') :=
    (Nat.isCoprime_iff_coprime.mpr hAD.symm).pow_right
  have hDpos : (0 : ℤ) < D := by exact_mod_cast (show 0 < D by omega)
  have hgTZ : (g : ℤ) * T = k * S := by exact_mod_cast hgT
  cases hv0 : v 0
  · -- first letter `false`: `k = 0`, so `T = 0`
    rw [hv0, if_neg (by decide), zero_add] at hT₁
    have hd : (D : ℤ) ∣ (0 - k) * (A : ℤ) ^ h' := by
      refine ⟨k * S₁ - g * T₁, ?_⟩
      have e1 : (T : ℤ) = D * T₁ := by exact_mod_cast hT₁
      have e2 : (S : ℤ) = (A : ℤ) ^ h' + D * S₁ := by exact_mod_cast hS₁
      rw [e1, e2] at hgTZ
      linear_combination hgTZ
    have hk0 : (0 : ℤ) - k = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd (hcopZ.dvd_of_dvd_mul_right hd)
      rw [abs_lt]
      constructor
      · have : (k : ℤ) ≤ g := by exact_mod_cast hkg
        have : (g : ℤ) < D := by exact_mod_cast hgD
        linarith
      · have : (0 : ℤ) ≤ k := by positivity
        linarith
    have hk0' : k = 0 := by omega
    have hTz : T = 0 := by rw [hk, hk0', mul_zero]
    intro i j
    rw [hT0 hTz i, hT0 hTz j]
  · -- first letter `true`: `k = g`, so `T = S`
    rw [hv0, if_pos rfl] at hT₁
    have hd : (D : ℤ) ∣ (g - k) * (A : ℤ) ^ h' := by
      refine ⟨k * S₁ - g * T₁, ?_⟩
      have e1 : (T : ℤ) = (A : ℤ) ^ h' + D * T₁ := by exact_mod_cast hT₁
      have e2 : (S : ℤ) = (A : ℤ) ^ h' + D * S₁ := by exact_mod_cast hS₁
      rw [e1, e2] at hgTZ
      linear_combination hgTZ
    have hkg' : (g : ℤ) - k = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd (hcopZ.dvd_of_dvd_mul_right hd)
      rw [abs_lt]
      constructor
      · have : (k : ℤ) ≤ g := by exact_mod_cast hkg
        have : (g : ℤ) < D := by exact_mod_cast hgD
        linarith
      · have : (0 : ℤ) ≤ k := by positivity
        have : (g : ℤ) < D := by exact_mod_cast hgD
        linarith
    have hkg'' : k = g := by omega
    have hTS : T = S := by rw [hk, hkg'', hS', mul_comm]
    have hFz : F = 0 := by omega
    intro i j
    rw [hF0 hFz i, hF0 hFz j]

/-- The hypotheses are satisfiable: `A = 3`, `D = 4`, `h = 2`, `c = 1`, the constant mask `true`
(`S = 7`, `gcd(1, 7) = 1 < 4`, `7 ∣ 7`). -/
theorem mask_constant_example :
    Nat.gcd 1 (∑ i : Fin 2, 3 ^ (2 - 1 - i.val) * 4 ^ i.val) < 4 ∧
      (∑ i : Fin 2, 3 ^ (2 - 1 - i.val) * 4 ^ i.val) ∣
        1 * ∑ i : Fin 2, (if (fun _ => true : Fin 2 → Bool) i then 3 ^ (2 - 1 - i.val) * 4 ^ i.val
          else 0) := by
  norm_num [Fin.sum_univ_succ]

end FrozenGapBinary

theorem solution (A D h c : ℕ) (hA : 0 < A) (hD : 1 < D) (hAD : Nat.Coprime A D) (hh : 0 < h)
    (v : Fin h → Bool)
    (hsmall : Nat.gcd c (∑ i : Fin h, A ^ (h - 1 - i.val) * D ^ i.val) < D)
    (hdiv : (∑ i : Fin h, A ^ (h - 1 - i.val) * D ^ i.val) ∣
      c * ∑ i : Fin h, (if v i then A ^ (h - 1 - i.val) * D ^ i.val else 0)) :
    ∀ i j : Fin h, v i = v j :=
  FrozenGapBinary.mask_constant_of_dvd A D h c hA hD hAD hh v hsmall hdiv
