-- Prove2me | solution 1 for ICSCompute.eq_6_8
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T11:14:51.386602+00:00
-- url     : https://prove2.me/submissions/a557c550-0dd7-4042-8114-e0919dea9c86

import Mathlib
import Definitions.hex_2f.hex_b6.Def_ICSCompute_Tmat

open ICSCompute in
theorem solution {E : Type*} [Fintype E] [DecidableEq E] (B : Matrix (Bool × E) (Bool × E) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Bool × E) ℂ) (u u' : Bool) :
    ∑ v : Bool, Bsub B u v * (Bsub B u' v).conjTranspose = if u = u' then 1 else 0 := by
  have h1 : B * star B = 1 := Matrix.mem_unitaryGroup_iff.mp hB
  ext e e'
  have h2 := congrFun (congrFun h1 (u, e)) (u', e')
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at h2
  simp only [Matrix.sum_apply, Matrix.mul_apply, Bsub, Matrix.conjTranspose_apply, Matrix.of_apply]
  simp only [Matrix.star_apply] at h2
  rw [h2]
  by_cases h : u = u' <;> by_cases h' : e = e' <;> simp [h, h', Matrix.one_apply]
