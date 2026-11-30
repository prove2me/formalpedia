-- Prove2me | solution 1 for PI.StrongApproxE.local_dense_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:36:56.493194+00:00
-- url     : https://prove2.me/submissions/490f07b4-589a-4afe-babb-ba1cc758ce0b

import Mathlib
import Definitions.hex_e2.hex_2d.Def_Formalism_PeriodIntegrals_StrongApproxE
import Definitions.hex_f5.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StrongApproximation_LocSmall
import Definitions.hex_1b.hex_96.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StrongApproximation_LocalIntegralOfSubstitution
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField ValuativeRel
open PI PI.StrongApproxE
open Formalism.MainNotions.S.Loc
namespace PI.StrongApproxE
theorem _root_.solution : LocDense := by
  intro F E _ _ _ _ _ sig p L V hV α
  have := L.lf
  have ho : IsOpen {x : L.Fp | x - α ∈ V} := hV.preimage (continuous_sub_right α)
  obtain ⟨a, ha⟩ := L.dense.exists_mem_open ho ⟨α, by simp⟩
  exact ⟨a, ha⟩
end PI.StrongApproxE
