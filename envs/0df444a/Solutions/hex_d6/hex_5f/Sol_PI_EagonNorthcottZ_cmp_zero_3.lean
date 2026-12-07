-- Prove2me | solution 3 for PI.EagonNorthcottZ.cmp_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:29:38.987799+00:00
-- url     : https://prove2.me/submissions/21049aee-69e1-483c-b9d1-919c2539d215

import Mathlib
import Definitions.hex_20.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_EagonNorthcottIntegral_DivisionPartitionTotal
import Definitions.hex_2c.hex_9c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_EagonNorthcottIntegral_LatticeInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.EagonNorthcottZ
open MvPolynomial
theorem solution {D : ℕ} (β : Fin D →₀ ℕ) : cmp β (0 : P D) = 0 := by 
  first | rfl | exact map_zero _ | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | ring | omega
