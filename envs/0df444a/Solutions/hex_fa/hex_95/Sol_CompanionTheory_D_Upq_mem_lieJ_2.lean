-- Prove2me | solution 2 for CompanionTheory.D.Upq.mem_lieJ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:57:39.289808+00:00
-- url     : https://prove2.me/submissions/5f3487e1-5982-4254-bf56-d577a3ae66f2

import Mathlib
import Definitions.hex_97.hex_46.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_ContDiffOnExpPartialHomeomorphSymm
import Definitions.hex_04.hex_75.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_ExistsUniqueComplexification
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq
open Matrix
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : Type*} [Fintype n] [DecidableEq n]
variable (J : Matrix n n ℂ)
theorem solution {X : Matrix n n ℂ} : X ∈ lieJ J ↔ Xᴴ * J + J * X = 0 := by 
  exact Iff.rfl
