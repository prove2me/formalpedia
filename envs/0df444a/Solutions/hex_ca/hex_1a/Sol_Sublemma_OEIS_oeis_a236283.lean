-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a236283
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:57:05.184731+00:00
-- url     : https://prove2.me/submissions/fece5988-cc47-4d21-b3eb-50766ba37053

import Mathlib
import Definitions.hex_b1.hex_97.Def_Sublemma_Rem_oeis_a236283

set_option autoImplicit false

open Problem
open PowerSeries

-- Original proof: @rtflynn. Cyclic-group kernel count simplification: @rgoldman73-dev.

namespace A236283P
open MulAction Problem DihedralGroup

lemma cardT (n : ℕ) [NeZero n] :
    Nat.card {y : ZMod n // 2 * y = 0} = if Even n then 2 else 1 := by
  have e : {y : ZMod n // 2 * y = 0} ≃ (nsmulAddMonoidHom 2 : ZMod n →+ ZMod n).ker :=
    Equiv.subtypeEquivRight (fun y => by simp [nsmul_eq_mul])
  rw [Nat.card_congr e, IsAddCyclic.card_nsmulAddMonoidHom_ker, Nat.card_zmod]
  split_ifs with h
  · exact Nat.gcd_eq_right (even_iff_two_dvd.mp h)
  · exact Nat.coprime_two_right.mpr (Nat.not_even_iff_odd.mp h)

lemma smul_apply_r (n k : ℕ) (i : ZMod n) (x : Fin k → ZMod n) (j : Fin k) :
    (r i • x) j = x j + i := rfl

lemma smul_apply_sr (n k : ℕ) (i : ZMod n) (x : Fin k → ZMod n) (j : Fin k) :
    (sr i • x) j = -i - x j := rfl

lemma fix_r (n k : ℕ) [NeZero n] (i : ZMod n) :
    Nat.card (fixedBy (Fin (k + 1) → ZMod n) (r i)) = if i = 0 then n ^ (k + 1) else 0 := by
  split_ifs with h
  · subst h
    rw [show (r 0 : DihedralGroup n) = 1 from rfl, fixedBy_one_eq_univ, Set.univ.eq_def,
      ← Set.univ.eq_def, Nat.card_univ, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  · rw [Nat.card_eq_zero]
    left
    refine ⟨fun ⟨x, hx⟩ => h ?_⟩
    have := congrFun (hx : r i • x = x) 0
    rw [smul_apply_r] at this
    simpa using this

lemma fix_sr (n k : ℕ) (i : ZMod n) :
    fixedBy (Fin k → ZMod n) (sr i) = {x | ∀ j, -i - x j = x j} := by
  ext x
  simp only [mem_fixedBy, Set.mem_ofPred_eq, funext_iff, smul_apply_sr]

def sigmaEquiv (n k : ℕ) :
    (Σ i : ZMod n, {x : Fin (k + 1) → ZMod n // ∀ j, -i - x j = x j}) ≃
      ZMod n × (Fin k → {y : ZMod n // 2 * y = 0}) where
  toFun s := (s.2.1 0, fun j => ⟨s.2.1 j.succ - s.2.1 0, by
    have h1 := s.2.2 j.succ
    have h0 := s.2.2 0
    linear_combination (-1 : ZMod n) * h1 + h0⟩)
  invFun p := ⟨-2 * p.1, Fin.cons p.1 (fun j => p.1 + (p.2 j).1), by
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [Fin.cons_zero]
      ring
    · simp only [Fin.cons_succ]
      linear_combination (-1 : ZMod n) * (p.2 j).2⟩
  left_inv s := by
    obtain ⟨i, x, hx⟩ := s
    refine Sigma.subtype_ext ?_ ?_
    · show -2 * x 0 = i
      linear_combination hx 0
    · funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · simp
  right_inv p := by
    obtain ⟨c, d⟩ := p
    simp only [Fin.cons_zero, Fin.cons_succ, Prod.mk.injEq, true_and]
    funext j
    ext
    simp

lemma sum_fix_sr (n k : ℕ) [NeZero n] :
    ∑ i : ZMod n, Nat.card (fixedBy (Fin (k + 1) → ZMod n) (sr i)) =
      n * (if Even n then 2 else 1) ^ k := by
  have hc : ∀ i : ZMod n, Nat.card (fixedBy (Fin (k + 1) → ZMod n) (sr i)) =
      Nat.card {x : Fin (k + 1) → ZMod n // ∀ j, -i - x j = x j} := fun i => by
    rw [fix_sr]; rfl
  simp only [hc]
  rw [← Nat.card_sigma]
  rw [Nat.card_congr (sigmaEquiv n k), Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin,
    cardT]

lemma burnside (n k : ℕ) [NeZero n] :
    Nat.card (orbitRel.Quotient (DihedralGroup n) (Fin (k + 1) → ZMod n)) * (2 * n) =
      n ^ (k + 1) + n * (if Even n then 2 else 1) ^ k := by
  classical
  have hb := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (DihedralGroup n)
    (Fin (k + 1) → ZMod n)
  rw [DihedralGroup.card] at hb
  have hs : ∑ g : DihedralGroup n, Fintype.card (fixedBy (Fin (k + 1) → ZMod n) g) =
      ∑ g : DihedralGroup n, Nat.card (fixedBy (Fin (k + 1) → ZMod n) g) := by
    simp only [Nat.card_eq_fintype_card]
  rw [Nat.card_eq_fintype_card, ← hb, hs]
  rw [← (Fintype.sum_equiv DihedralGroup.equivSum.symm _ _ (fun _ => rfl)), Fintype.sum_sum_type]
  simp only [DihedralGroup.equivSum_symm_apply]
  rw [sum_fix_sr]
  simp only [fix_r, Finset.sum_ite_eq', Finset.mem_univ, if_true]

end A236283P

namespace A236283P
open Problem PowerSeries

lemma two_a (n : ℕ) (hn : 1 ≤ n) : a n * 2 = n ^ 2 + (if Even n then 2 else 1) ^ 2 := by
  have : NeZero n := ⟨by omega⟩
  have h : a n * (2 * n) = n ^ 3 + n * (if Even n then 2 else 1) ^ 2 := burnside n 2
  exact Nat.eq_of_mul_eq_mul_left hn (by rw [show n * (a n * 2) = a n * (2 * n) by ring, h]; ring)

lemma cf (n : ℕ) (hn : 1 ≤ n) : (a n : ℚ) = (5 + 3 * (-1) ^ n + 2 * (n : ℚ) ^ 2) / 4 := by
  have := congrArg (Nat.cast (R := ℚ)) (two_a n hn)
  rcases Nat.even_or_odd n with h | h
  · simp [h, h.neg_one_pow] at this ⊢; linarith
  · simp [h.neg_one_pow, Nat.not_even_iff_odd.2 h] at this ⊢; linarith

lemma cf' (n : ℕ) : (a (n + 1) : ℚ) = (5 + 3 * (-1) ^ (n + 1) + 2 * ((n + 1 : ℕ) : ℚ) ^ 2) / 4 :=
  cf _ (by omega)

lemma rec (n : ℕ) (hn : 5 ≤ n) : (a n : ℤ) = 2 * a (n - 1) - 2 * a (n - 3) + a (n - 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  have : (a (m + 5) : ℚ) = 2 * a (m + 4) - 2 * a (m + 2) + a (m + 1) := by simp [cf']; ring
  simp; exact_mod_cast this

lemma gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else a n) * ((X - 1) ^ 3 * (X + 1) : ℚ⟦X⟧) =
    -X * (2 * X ^ 3 - 3 * X ^ 2 + 2 * X + 1) := by
  rw [show ((X - 1) ^ 3 * (X + 1) : ℚ⟦X⟧) = X ^ 4 - X ^ 3 - X ^ 3 + X ^ 1 + X ^ 1 - 1 by ring,
    show (-X * (2 * X ^ 3 - 3 * X ^ 2 + 2 * X + 1) : ℚ⟦X⟧) =
      X ^ 3 + X ^ 3 + X ^ 3 - X ^ 4 - X ^ 4 - X ^ 2 - X ^ 2 - X ^ 1 by ring]
  ext n
  simp only [mul_sub, mul_add, mul_one, map_sub, map_add, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
  rcases n with _ | _ | _ | _ | _ | m <;> simp [cf'] <;> ring

end A236283P

theorem solution :
    (∀ n : ℕ, 1 ≤ n → (a n : ℚ) = (5 + 3 * (-1) ^ n + 2 * (n : ℚ) ^ 2) / 4) ∧
    (∀ n : ℕ, 5 ≤ n → (a n : ℤ) = 2 * a (n - 1) - 2 * a (n - 3) + a (n - 4)) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else a n) * ((X - 1) ^ 3 * (X + 1) : ℚ⟦X⟧) =
      -X * (2 * X ^ 3 - 3 * X ^ 2 + 2 * X + 1) :=
  ⟨A236283P.cf, A236283P.rec, A236283P.gf⟩
