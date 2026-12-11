-- Prove2me | solution 1 for SU2Migdal.chebU_ode_eval
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:15:52.510306+00:00
-- url     : https://prove2.me/submissions/0366d1d2-c789-4e8c-918f-452460ccedb5

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN
import Theorems.hex_9c.hex_ce.Thm_SU2Migdal_chebU_companions
import Theorems.hex_4f.hex_62.Thm_SU2Migdal_chebU_deriv2_succ2
import Theorems.hex_cf.hex_b7.Thm_SU2Migdal_chebU_deriv_succ2
import Theorems.hex_50.hex_12.Thm_SU2Migdal_chebU_eval_succ2

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem solution (n : Nat) (w : Int) :
    (1 - w * w) * pEval (pDeriv (pDeriv (chebU n))) w
      - 3 * w * pEval (pDeriv (chebU n)) w
      + casimir4 n * pEval (chebU n) w = 0 := by
  match n with
  | 0 => simp [chebU, pDeriv, pDerivAux, pEval, casimir4]
  | 1 => simp [chebU, pDeriv, pDerivAux, pEval, casimir4]; grind
  | k + 2 =>
    have h1 := solution (k + 1) w
    have h0 := solution k w
    have h_fwd := (chebU_companions k w).1
    have h_u2 := chebU_eval_succ2 k w
    have h_du2 := chebU_deriv_succ2 k w
    have h_d2u2 := chebU_deriv2_succ2 k w
    simp only [casimir4] at h1 h0 ⊢
    have hk1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    have hk2 : ((k + 2 : Nat) : Int) = (k : Int) + 2 := by omega
    rw [hk1] at h1
    rw [hk2]
    generalize pEval (chebU k) w = u0 at *
    generalize pEval (chebU (k + 1)) w = u1 at *
    generalize pEval (chebU (k + 2)) w = u2 at *
    generalize pEval (pDeriv (chebU k)) w = du0 at *
    generalize pEval (pDeriv (chebU (k + 1))) w = du1 at *
    generalize pEval (pDeriv (chebU (k + 2))) w = du2 at *
    generalize pEval (pDeriv (pDeriv (chebU k))) w = d2u0 at *
    generalize pEval (pDeriv (pDeriv (chebU (k + 1)))) w = d2u1 at *
    generalize pEval (pDeriv (pDeriv (chebU (k + 2)))) w = d2u2 at *
    have h1' : (1 - w * w) * d2u1 = 3 * w * du1 - ((k : Int) + 1) * ((k : Int) + 1 + 2) * u1 := by omega
    have h0' : (1 - w * w) * d2u0 = 3 * w * du0 - (k : Int) * ((k : Int) + 2) * u0 := by omega
    have hsub : (1 - w * w) * d2u2 =
        4 * ((1 - w * w) * du1) + 2 * w * ((1 - w * w) * d2u1) - (1 - w * w) * d2u0 := by
      rw [h_d2u2]; grind
    rw [hsub, h_fwd, h1', h0', h_du2, h_u2]
    grind
