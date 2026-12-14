-- Prove2me | solution 4 for PI.EagonNorthcottZ.cmp_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:47:10.310143+00:00
-- url     : https://prove2.me/submissions/ab5b6192-dde8-40dd-9b84-9b0f9ea5e123

import Mathlib
import Definitions.hex_20.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_EagonNorthcottIntegral_DivisionPartitionTotal
import Definitions.hex_2c.hex_9c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_EagonNorthcottIntegral_LatticeInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.EagonNorthcottZ
open MvPolynomial
theorem solution {D : ℕ} (β : Fin D →₀ ℕ) : cmp β (0 : P D) = 0 := by
  try intros
  first | rfl | trivial | simp | (ext; simp) | omega | norm_num | simp_all
