-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ComplexSets_LinearNoetherNormalization_pullback_comp_rename_f0fac24457e4
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:42:43.67234+00:00
-- url     : https://prove2.me/submissions/5bcb8ddc-afb5-4dcb-8e8e-3dee9aeda2a7

import Definitions.hex_6e.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_Statements
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic
set_option autoImplicit false
noncomputable section
open GroundTheory.Heights₂.Heights.ComplexSets MvPolynomial

theorem solution {d e n : ℕ} (h : e ≤ d) (A : Matrix (Fin d) (Fin n) ℂ) :
    (pullback A).comp (rename (Fin.castLE h)) = pullback (A.submatrix (Fin.castLE h) id) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, rename_X, pullback, aeval_X]
  rfl

#check solution
#print axioms solution
