-- Prove2me | solution 1 for ClassNumberFormula.discr_ne_one_of_finrank_two
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T11:24:54.39506+00:00
-- url     : https://prove2.me/submissions/1046740d-7b74-497f-9456-dbdc1f02f962

import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker

set_option autoImplicit false

open NumberField

/-- Hermite–Minkowski: nontrivial number fields have `|discr| > 2`, so `discr ≠ 1`. -/
theorem solution (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) :
    discr K ≠ 1 := by
  have hgt : 2 < |discr K| := NumberField.abs_discr_gt_two (by omega)
  intro h1
  rw [h1] at hgt
  norm_num at hgt
