-- Prove2me | solution 1 for PI.LocHerm.OProj.locOProj_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:16:07.925189+00:00
-- url     : https://prove2.me/submissions/857d4319-f6f3-4161-8c31-369f3ded9704

import Mathlib
import Definitions.hex_9d.hex_49.Def_Formalism_PeriodIntegrals_LocHerm
import Definitions.hex_99.hex_a8.Def_Formalism_PeriodIntegrals_AlgebraMapMemO
import Definitions.hex_41.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalOrderProjection_LocOProjOf
import Theorems.hex_c6.hex_f9.Thm_PI_LocHerm_SlopeTestRemainingChoices_exists_theta


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open Formalism.MainNotions.S.Loc
open PI PI.LocHerm PI.LocHerm.OProj
namespace PI.LocHerm.OProj
theorem _root_.solution (hS : SqCase) (hN : NonSqCase) : PI.LocHerm.LocOProj := by
  intro F _ _ _ E _ _ _ _ M hM
  haveI := hM.loc
  haveI := hM.char0
  obtain ⟨θ, hθ, hc, D, hD0, hD⟩ := PI.LocHerm.SlopeTestRemainingChoices.exists_theta (L := M.L)
  by_cases hs : ∃ s : F, s * s = D
  · exact hS F E M hM θ hθ hc D hD0 hD hs
  · exact hN F E M hM θ hθ hc D hD0 hD hs
end PI.LocHerm.OProj
