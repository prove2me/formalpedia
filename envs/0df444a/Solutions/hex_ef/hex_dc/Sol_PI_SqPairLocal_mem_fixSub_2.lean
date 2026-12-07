-- Prove2me | solution 2 for PI.SqPairLocal.mem_fixSub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:58:07.69597+00:00
-- url     : https://prove2.me/submissions/6645d962-a903-40ef-8051-0fb10663bd0e

import Mathlib
import Definitions.hex_77.hex_66.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairLocal_SqPairLocalOfSteps
import Definitions.hex_b2.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairLocal_MemFixSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open PI PI.SqPairLocal
theorem solution {R : Type} [CommRing R] (σ : R ≃+* R) (x : R) : x ∈ fixSub σ ↔ σ x = x := by 
  exact Iff.rfl
