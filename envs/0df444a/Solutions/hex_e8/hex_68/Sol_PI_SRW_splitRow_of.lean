-- Prove2me | solution 1 for PI.SRW.splitRow_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:32:27.039824+00:00
-- url     : https://prove2.me/submissions/27413b3b-e4bc-4d79-be65-1f326e7e1cfb

import Mathlib
import Definitions.hex_bd.hex_49.Def_Formalism_PeriodIntegrals_SplitRow
import Definitions.hex_e0.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_CoreStep
import Definitions.hex_c4.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_SplitRowOf
import Theorems.hex_a4.hex_ee.Thm_Formalism_L2_SG_Saturated_latSpan_aaS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.SRW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.SRW
theorem _root_.solution (hc : CoreStep) (ha : AaStep) (ht : TrStep) : PI.SplitRow.SplitRow := by
  intro D u F0 Λ hΛ
  obtain ⟨hg, hF, hX⟩ := hΛ
  exact hc _ _ _ _ _ F0 Λ ⟨hg.1, hF.2.1, hF.2.2.1.1, hF.2.2.2.2,
    hX.trans (Formalism.L2.SG.Saturated.latSpan_aaS D F0).symm,
    fun a => (ha D a).1, fun a => (ha D a).2, ht D⟩
end PI.SRW
