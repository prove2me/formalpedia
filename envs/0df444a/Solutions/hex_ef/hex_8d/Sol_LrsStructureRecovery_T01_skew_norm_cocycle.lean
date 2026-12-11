-- Prove2me | solution 1 for LrsStructureRecovery.T01_skew_norm_cocycle
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:13:29.606908+00:00
-- url     : https://prove2.me/submissions/76056c06-1833-4c8f-bc88-4c3b6d5af9b1

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N
import Theorems.hex_1c.hex_24.Thm_LrsStructureRecovery_iterFrob_add
import Theorems.hex_2d.hex_04.Thm_LrsStructureRecovery_iterFrob_mul
import Theorems.hex_4d.hex_c4.Thm_LrsStructureRecovery_iterFrob_one

open LrsStructureRecovery

theorem solution (f : Int → Int)
    (hmul : ∀ x y, f (x * y) = f x * f y) (hone : f 1 = 1)
    (a : Int) (i j : Nat) :
    skewNorm f a (i + j) = skewNorm f a i * iterFrob f i (skewNorm f a j) := by
  induction j with
  | zero =>
    simp [skewNorm, iterFrob_one f hone i]
  | succ j ih =>
    have hsucc : i + (j + 1) = (i + j) + 1 := by omega
    rw [hsucc, skewNorm, ih, skewNorm, iterFrob_mul f hmul, Int.mul_assoc]
    have hcomm : iterFrob f (i + j) a = iterFrob f i (iterFrob f j a) := iterFrob_add f i j a
    rw [hcomm]
