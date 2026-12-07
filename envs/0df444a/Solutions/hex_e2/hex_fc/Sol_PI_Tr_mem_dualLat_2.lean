-- Prove2me | solution 2 for PI.Tr.mem_dualLat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:55:00.521957+00:00
-- url     : https://prove2.me/submissions/4e7f38b1-601a-4bb0-85ea-77f4411fc9ad

import Mathlib
import Definitions.hex_b9.hex_08.Def_Formalism_PeriodIntegrals_Transference
import Definitions.hex_b2.hex_42.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeTransference_TransferenceKey
import Definitions.hex_63.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeTransference_DualTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open scoped Real
noncomputable section
open PI PI.Tr
theorem solution {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Λ : Submodule ℤ E}
    {y : E} : y ∈ dualLat Λ ↔ ∀ x ∈ Λ, ∃ n : ℤ, inner ℝ x y = (n : ℝ) := by 
  exact Iff.rfl
