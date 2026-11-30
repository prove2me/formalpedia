-- Prove2me | solution 1 for BN.mulVec_sum_last
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T08:58:54.969424+00:00
-- url     : https://prove2.me/submissions/8393376d-2c76-4160-9972-caface729612

import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

open Matrix
open scoped BigOperators

set_option autoImplicit false

theorem solution {m : ℕ} (Z : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (x : Fin (m + 1) → ℝ) :
    (Z *ᵥ x) (Fin.last m) =
      (fun i : Fin m => Z (Fin.last m) i.castSucc) ⬝ᵥ (fun j => x j.castSucc) +
      Z (Fin.last m) (Fin.last m) * x (Fin.last m) := by
  simp [mulVec, dotProduct, Fin.sum_univ_castSucc]
