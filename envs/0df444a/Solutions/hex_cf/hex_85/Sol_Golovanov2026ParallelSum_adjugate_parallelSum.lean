-- Prove2me | solution 1 for Golovanov2026ParallelSum.adjugate_parallelSum
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T09:22:39.953726+00:00
-- url     : https://prove2.me/submissions/4251d84a-8be0-40db-8e5a-905859a3a3a5

import Definitions.hex_71.hex_e2.Def_Golovanov2026ParallelSum_Defs
import Mathlib
open Golovanov2026ParallelSum

open Matrix

theorem solution {m : ℕ} {R : Type*} [CommRing R] (A C : Matrix (Fin m) (Fin m) R)
    (hS : IsUnit (A + C).det) :
    (A + C).det • adjugate (A * (A + C)⁻¹ * C) = A.det • adjugate C + C.det • adjugate A := by
  set S := A + C with hSdef
  have hXS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS
  have hdet : S.det * S⁻¹.det = 1 := by
    rw [← Matrix.det_mul, Matrix.mul_nonsing_inv S hS, Matrix.det_one]
  have hadjX : S.det • adjugate S⁻¹ = S := by
    have h1 : adjugate S⁻¹ = S⁻¹.det • S := by
      calc adjugate S⁻¹ = adjugate S⁻¹ * (S⁻¹ * S) := by rw [hXS, Matrix.mul_one]
        _ = (adjugate S⁻¹ * S⁻¹) * S := by rw [Matrix.mul_assoc]
        _ = S⁻¹.det • S := by rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
    rw [h1, smul_smul, hdet, one_smul]
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib]
  have e : S.det • (C.adjugate * (S⁻¹.adjugate * A.adjugate)) = C.adjugate * ((S.det • S⁻¹.adjugate) * A.adjugate) := by
    rw [Matrix.smul_mul, Matrix.mul_smul]
  rw [e, hadjX, hSdef, Matrix.add_mul, Matrix.mul_add, Matrix.mul_adjugate, ← Matrix.mul_assoc, Matrix.adjugate_mul]
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]


