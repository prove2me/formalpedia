-- Prove2me | solution 1 for ssc_d1_binary_factor_match
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:57:04.37169+00:00
-- url     : https://prove2.me/submissions/af237c52-5919-4f18-b743-53bda0db3ac5

import Definitions.hex_eb.hex_52.Def_SscModulusSearch
import Theorems.hex_39.hex_74.Thm_ssc_d1_word_polynomial

open Ssc.D1

theorem solution {l r n : ℕ} (split : l+r=n) (v : Fin l → Bool) (u : Fin r → Bool) (w : Fin n → Bool) :
    factorMatch v u w=true ↔ wordPolynomial (R:=ZMod 2) w=wordPolynomial v*wordPolynomial u := by
  classical
  have A := ssc_d1_word_polynomial (R:=ZMod 2) v
  have B := ssc_d1_word_polynomial (R:=ZMod 2) u
  have C := ssc_d1_word_polynomial (R:=ZMod 2) w
  have prod (i : ℕ) : ((wordPolynomial (R:=ZMod 2) v)*(wordPolynomial u)).coeff i=
      (Finset.antidiagonal i).sum (fun k => monicDigit (R:=ZMod 2) v k.1*monicDigit u k.2) := by
    rw [Polynomial.coeff_mul]
    simp_rw [A.2.2,B.2.2]
  have total : ((wordPolynomial (R:=ZMod 2) v)*(wordPolynomial u)).natDegree=n := by
    rw [Polynomial.natDegree_mul A.1.ne_zero B.1.ne_zero,A.2.1,B.2.1,split]
  unfold factorMatch
  rw [List.all_eq_true]
  constructor
  · intro check
    ext i
    by_cases h : i<n+1
    · rw [C.2.2,prod]
      exact of_decide_eq_true (check i (List.mem_range.mpr h))
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (C.2.1.trans_lt (by omega)),
        Polynomial.coeff_eq_zero_of_natDegree_lt (total.trans_lt (by omega))]
  · intro eq i _
    apply decide_eq_true
    rw [←C.2.2,←prod,eq]
