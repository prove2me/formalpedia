-- Prove2me | solution 1 for BSSN.evolution_equation_auxiliary_variables
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:51:06.519648+00:00
-- url     : https://prove2.me/submissions/d9b6e1a9-f97b-47a3-bc23-5f44dd99b219

import Definitions.hex_42.hex_5d.Def_BSSN
set_option autoImplicit false

theorem solution (D : BSSN.BSSNData) (alpha : ℝ)
    (S dgamma : Matrix (Fin 3) (Fin 3) ℝ)
    (hdgamma : dgamma = -2 • (alpha • D.K) + S) :
    dgamma = -2 • (alpha • BSSN.Aij D) - (2 * alpha / 3) • (BSSN.traceK D) • D.gamma + S := by
  rw [hdgamma]
  ext i j
  simp only [BSSN.Aij, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

#print axioms solution
