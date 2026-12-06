-- Prove2me | solution 1 for ssc_d1_modulus_output
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:02:37.463502+00:00
-- url     : https://prove2.me/submissions/6ce77a6f-21e4-46e8-94a8-19ce8dc44eff

import Theorems.hex_b1.hex_1f.Thm_ssc_d1_modulus_search
import Theorems.hex_f8.hex_34.Thm_ssc_d1_recursive_output


set_option maxHeartbeats 1000000 in
theorem solution (C b : ℕ) (hC : 0<C) (I : Ssc.D1.Input) (entry : Ssc.D1.Entry I) (admissible : Ssc.D1.Admissible C b I) :
    let e := Ssc.D1.extensionDegree C I.s
    ∃ w : Fin e → Bool, Ssc.D1.selectModulus e=some w ∧
      ∃ mon : (Ssc.D1.wordPolynomial (R:=ℤ) w).Monic,
        Ssc.D1.treeOutput I entry mon=Ssc.D1.record I (Ssc.D1.value I entry) ∧
        (e-1)*(2^e)^2 ≤ e*(2*(2*(C*I.s)*(I.s+1)+1))^2 := by
  let e := Ssc.D1.extensionDegree C I.s
  let bound := 2*(C*I.s)*(I.s+1)+1
  have cs := Nat.mul_pos hC (show 0<I.s from Nat.lt_of_lt_of_le (by decide : 0<2) admissible.1)
  have more : 1<bound := by dsimp [bound]; nlinarith
  have pos : 0<e := Nat.clog_pos (by decide : 1<2) more
  obtain ⟨w,found,mon,degree,_,irr⟩ := (ssc_d1_modulus_search e pos).1
  have fp : 0<(Ssc.D1.wordPolynomial (R:=ℤ) w).natDegree := lt_of_lt_of_eq pos degree.symm
  have out := ssc_d1_recursive_output (f:=Ssc.D1.wordPolynomial (R:=ℤ) w) I entry mon fp irr admissible.2.2.2.1 admissible.2.1
  refine ⟨w,found,mon,out,?_⟩
  have small := Nat.pow_pred_clog_lt_self (by decide : 1<2) more
  change 2^(e-1)<bound at small
  have words : 2^e<2*bound := by
    calc
      _ = 2*2^(e-1) := by conv_lhs => rw [show e=e-1+1 by omega,pow_succ']
      _ < _ := Nat.mul_lt_mul_of_pos_left small (by decide)
  exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.pow_le_pow_left words.le _)
