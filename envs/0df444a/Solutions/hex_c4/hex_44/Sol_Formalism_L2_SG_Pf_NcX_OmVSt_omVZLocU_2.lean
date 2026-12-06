-- Prove2me | solution 2 for Formalism.L2.SG.Pf.NcX.OmVSt.omVZLocU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T18:46:19.422881+00:00
-- url     : https://prove2.me/submissions/a537068c-f8f7-4256-aebc-f78e9f72a9fc

import Mathlib
import Definitions.hex_a9.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVMemEFHolds
import Definitions.hex_8a.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVScaleHoldsX
import Definitions.hex_16.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVBadTOfFfX
import Definitions.hex_59.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_FFInertBHolds
import Definitions.hex_4c.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_LocalOmegaVolumeUnique
import Definitions.hex_4d.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_OmegaUnramifiedHolds
import Definitions.hex_1a.hex_53.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVBadTHoldsX
import Theorems.hex_42.hex_c7.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmVZ_omVLocU_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcX Formalism.L2.SG.Pf.NcX.OmVSt
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {D : D7} (X : HidaSetting D) (u' : D.what₂.Word) (ψ : AddChar (AF X.B.I.F) ℂ)
namespace Formalism.L2.SG.Pf.NcX.OmVSt
theorem _root_.solution : OmVLocU X ψ := Formalism.L2.SG.Pf.NcVal.OmVSt.OmVZ.omVLocU_holds X ψ
end Formalism.L2.SG.Pf.NcX.OmVSt
