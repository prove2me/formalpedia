-- Prove2me | solution 1 for SymBoolFunc.period_difference_moments
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:49:14.802865+00:00
-- url     : https://prove2.me/submissions/4b61571c-c3a2-43be-89d3-b177c7326c38

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount

section

namespace SymBoolFunc

open Filter Polynomial Finset

theorem descFactorial_cast {k Q : ℕ} (h : Q ≤ k) :
    (k.descFactorial Q : ℂ) = (k.factorial : ℂ) / ((k - Q).factorial : ℂ) := by
  have hf : ((k - Q).factorial : ℂ) ≠ 0 := by exact_mod_cast (k - Q).factorial_ne_zero
  rw [eq_div_iff hf]
  exact_mod_cast (by rw [mul_comm]; exact Nat.factorial_mul_descFactorial h)

theorem choose_shift_identity {n Q k : ℕ} (hQk : Q ≤ k) (hkn : k ≤ n) :
    ((n - Q).choose (k - Q) : ℂ) * (n.descFactorial Q : ℂ) =
      (n.choose k : ℂ) * (k.descFactorial Q : ℂ) := by
  rw [Nat.cast_choose ℂ (by omega : k - Q ≤ n - Q), Nat.cast_choose ℂ hkn,
    descFactorial_cast (hQk.trans hkn), descFactorial_cast hQk,
    show n - Q - (k - Q) = n - k by omega]
  have h1 : ((k - Q).factorial : ℂ) ≠ 0 := by exact_mod_cast (k - Q).factorial_ne_zero
  have h2 : ((n - k).factorial : ℂ) ≠ 0 := by exact_mod_cast (n - k).factorial_ne_zero
  have h3 : ((n - Q).factorial : ℂ) ≠ 0 := by exact_mod_cast (n - Q).factorial_ne_zero
  have h4 : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  field_simp

theorem choose_tail_identity {n Q i : ℕ} (hi : i ≤ n - Q) (hQ : Q ≤ n) :
    ((n - Q).choose i : ℂ) * (n.descFactorial Q : ℂ) =
      (n.choose i : ℂ) * ((n - i).descFactorial Q : ℂ) := by
  rw [Nat.cast_choose ℂ hi, Nat.cast_choose ℂ (by omega : i ≤ n), descFactorial_cast hQ,
    descFactorial_cast (by omega : Q ≤ n - i), show n - Q - i = n - i - Q by omega]
  have h1 : ((n - i - Q).factorial : ℂ) ≠ 0 := by exact_mod_cast (n - i - Q).factorial_ne_zero
  have h2 : ((n - i).factorial : ℂ) ≠ 0 := by exact_mod_cast (n - i).factorial_ne_zero
  have h3 : ((n - Q).factorial : ℂ) ≠ 0 := by exact_mod_cast (n - Q).factorial_ne_zero
  have h4 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  field_simp

/-- Lemma `lem:degree-and-moments` in the variable `k`: moments of `Z` against polynomials of
degree below `r` vanish. -/
theorem moments_of_vanishing {n r : ℕ} {Z : ℤ → ℂ}
    (hvan : ∀ f : ℂ[X], f.degree < r → testPairing n f Z = 0) (χ : ℂ[X])
    (hχ : χ.natDegree < r) :
    ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) * χ.eval (k : ℂ) * Z k = 0 := by
  set f : ℂ[X] := χ.comp (C ((n : ℂ) / 2) - C (1 / 2 : ℂ) * X) with hf
  have hdeg : f.degree < r := by
    refine (degree_le_natDegree).trans_lt ?_
    have h1 : (C ((n : ℂ) / 2) - C (1 / 2 : ℂ) * X).natDegree ≤ 1 := by compute_degree
    have h2 : f.natDegree ≤ χ.natDegree := (natDegree_comp_le).trans (by nlinarith)
    exact_mod_cast h2.trans_lt hχ
  have h := hvan f hdeg
  rw [testPairing] at h
  rw [← h]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [hf, eval_comp]
  simp only [eval_sub, eval_C, eval_mul, eval_X]
  congr 3
  ring

theorem period_difference_moments__sol {n Q r : ℕ} (hQ : Q ≤ n) {Z : ℤ → ℂ}
    (hvan : ∀ f : ℂ[X], f.degree < r → testPairing n f Z = 0) (g : ℂ[X])
    (hg : g.natDegree + Q < r) :
    ∑ i ∈ range (n - Q + 1), (-1 : ℂ) ^ i * ((n - Q).choose i : ℂ) * g.eval (i : ℂ) *
      (Z (i + Q) - Z i) = 0 := by
  set D : ℂ := (n.descFactorial Q : ℂ) with hD
  have hD0 : D ≠ 0 := by
    rw [hD]; exact_mod_cast (Nat.descFactorial_eq_zero_iff_lt.not.mpr (by omega))
  set χ : ℂ[X] := C D⁻¹ * (C ((-1 : ℂ) ^ Q) * descPochhammer ℂ Q * g.comp (X - C (Q : ℂ)) -
    (descPochhammer ℂ Q).comp (C (n : ℂ) - X) * g) with hχ
  have hχdeg : χ.natDegree < r := by
    have h1 : (C ((-1 : ℂ) ^ Q) * descPochhammer ℂ Q * g.comp (X - C (Q : ℂ))).natDegree ≤
        Q + g.natDegree := by
      refine (natDegree_mul_le).trans (add_le_add ?_ ?_)
      · refine (natDegree_C_mul_le _ _).trans ?_
        rw [descPochhammer_natDegree]
      · refine (natDegree_comp_le).trans ?_
        have : (X - C (Q : ℂ)).natDegree ≤ 1 := by compute_degree
        nlinarith
    have h2 : ((descPochhammer ℂ Q).comp (C (n : ℂ) - X) * g).natDegree ≤ Q + g.natDegree := by
      refine (natDegree_mul_le).trans (add_le_add ?_ le_rfl)
      refine (natDegree_comp_le).trans ?_
      have : (C (n : ℂ) - X).natDegree ≤ 1 := by compute_degree
      rw [descPochhammer_natDegree]
      nlinarith
    calc χ.natDegree ≤ _ := natDegree_C_mul_le _ _
      _ ≤ max _ _ := natDegree_sub_le _ _
      _ ≤ Q + g.natDegree := max_le h1 h2
      _ < r := by omega
  have hmom := moments_of_vanishing hvan χ hχdeg
  have hχk : ∀ k ∈ range (n + 1), D * χ.eval (k : ℂ) =
      (-1 : ℂ) ^ Q * (k.descFactorial Q : ℂ) * g.eval ((k : ℂ) - Q) -
        ((n - k).descFactorial Q : ℂ) * g.eval (k : ℂ) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [hχ]
    simp only [eval_mul, eval_C, eval_sub, eval_comp, eval_X]
    rw [descPochhammer_eval_eq_descFactorial,
      show (n : ℂ) - k = ((n - k : ℕ) : ℂ) by push_cast [Nat.cast_sub hkn]; ring,
      descPochhammer_eval_eq_descFactorial]
    field_simp
  have hsplit : D * ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) * χ.eval (k : ℂ) * Z k =
      ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) * ((-1 : ℂ) ^ Q *
        (k.descFactorial Q : ℂ) * g.eval ((k : ℂ) - Q)) * Z k -
      ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) * (((n - k).descFactorial Q : ℂ) *
        g.eval (k : ℂ)) * Z k := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    have := hχk k hk
    linear_combination ((-1 : ℂ) ^ k * (n.choose k : ℂ) * Z k) * this
  have hA : ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) * ((-1 : ℂ) ^ Q *
      (k.descFactorial Q : ℂ) * g.eval ((k : ℂ) - Q)) * Z k =
      ∑ i ∈ range (n - Q + 1), (-1 : ℂ) ^ i * ((n - Q).choose i : ℂ) * D * g.eval (i : ℂ) *
        Z (i + Q) := by
    rw [← sum_range_add_sum_Ico _ (by omega : Q ≤ n + 1)]
    have h0 : ∑ k ∈ range Q, (-1 : ℂ) ^ k * (n.choose k : ℂ) * ((-1 : ℂ) ^ Q *
        (k.descFactorial Q : ℂ) * g.eval ((k : ℂ) - Q)) * Z k = 0 :=
      sum_eq_zero fun k hk ↦ by
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr (mem_range.mp hk)]; simp
    rw [h0, zero_add, sum_Ico_eq_sum_range, show n + 1 - Q = n - Q + 1 by omega]
    refine sum_congr rfl fun i hi ↦ ?_
    have hi' : i ≤ n - Q := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hid := choose_shift_identity (n := n) (Q := Q) (k := Q + i) (by omega) (by omega)
    rw [show Q + i - Q = i by omega] at hid
    have hsign : (-1 : ℂ) ^ (Q + i) * (-1) ^ Q = (-1) ^ i := by
      rw [pow_add, mul_comm ((-1 : ℂ) ^ Q), mul_assoc, ← pow_add, ← two_mul, pow_mul]
      norm_num
    have hcast : ((Q + i : ℕ) : ℂ) - Q = i := by push_cast; ring
    have hZ : ((Q + i : ℕ) : ℤ) = (i : ℤ) + Q := by push_cast; ring
    rw [hcast, hZ, hD]
    calc (-1 : ℂ) ^ (Q + i) * (n.choose (Q + i) : ℂ) * ((-1 : ℂ) ^ Q *
          ((Q + i).descFactorial Q : ℂ) * g.eval (i : ℂ)) * Z (i + Q)
        = ((-1 : ℂ) ^ (Q + i) * (-1) ^ Q) * ((n.choose (Q + i) : ℂ) *
            ((Q + i).descFactorial Q : ℂ)) * g.eval (i : ℂ) * Z (i + Q) := by ring
      _ = (-1 : ℂ) ^ i * (((n - Q).choose i : ℂ) * (n.descFactorial Q : ℂ)) * g.eval (i : ℂ) *
            Z (i + Q) := by rw [hsign, ← hid]
      _ = _ := by ring
  have hB : ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) * (((n - k).descFactorial Q : ℂ) *
      g.eval (k : ℂ)) * Z k =
      ∑ i ∈ range (n - Q + 1), (-1 : ℂ) ^ i * ((n - Q).choose i : ℂ) * D * g.eval (i : ℂ) *
        Z i := by
    rw [← sum_range_add_sum_Ico _ (by omega : n - Q + 1 ≤ n + 1)]
    have h0 : ∑ k ∈ Ico (n - Q + 1) (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) *
        (((n - k).descFactorial Q : ℂ) * g.eval (k : ℂ)) * Z k = 0 :=
      sum_eq_zero fun k hk ↦ by
        have := mem_Ico.mp hk
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]; simp
    rw [h0, add_zero]
    refine sum_congr rfl fun i hi ↦ ?_
    have hi' : i ≤ n - Q := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hid := choose_tail_identity hi' hQ
    rw [hD]
    calc (-1 : ℂ) ^ i * (n.choose i : ℂ) * (((n - i).descFactorial Q : ℂ) * g.eval (i : ℂ)) *
          Z i = (-1 : ℂ) ^ i * ((n.choose i : ℂ) * ((n - i).descFactorial Q : ℂ)) *
            g.eval (i : ℂ) * Z i := by ring
      _ = (-1 : ℂ) ^ i * (((n - Q).choose i : ℂ) * (n.descFactorial Q : ℂ)) *
            g.eval (i : ℂ) * Z i := by rw [← hid]
      _ = _ := by ring
  have hfinal : D * ∑ i ∈ range (n - Q + 1), (-1 : ℂ) ^ i * ((n - Q).choose i : ℂ) *
      g.eval (i : ℂ) * (Z (i + Q) - Z i) = 0 := by
    have e : D * ∑ i ∈ range (n - Q + 1), (-1 : ℂ) ^ i * ((n - Q).choose i : ℂ) *
        g.eval (i : ℂ) * (Z (i + Q) - Z i) =
        ∑ i ∈ range (n - Q + 1), (-1 : ℂ) ^ i * ((n - Q).choose i : ℂ) * D * g.eval (i : ℂ) *
          Z (i + Q) -
        ∑ i ∈ range (n - Q + 1), (-1 : ℂ) ^ i * ((n - Q).choose i : ℂ) * D * g.eval (i : ℂ) *
          Z i := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ ↦ by ring
    rw [e, ← hA, ← hB, ← hsplit, hmom, mul_zero]
  exact (mul_eq_zero.mp hfinal).resolve_left hD0

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.period_difference_moments__sol := @SymBoolFunc.period_difference_moments__sol
