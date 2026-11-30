-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_admitted_kFinSmooth_of__9721df7bda94
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:09:34.964224+00:00
-- url     : https://prove2.me/submissions/b01164cb-142f-4aa4-bd2d-f97c6ae5265e

import Definitions.hex_48.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_CompactDerivativesBounded
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_85.hex_37.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ExpansionFromLemmaB
import Definitions.hex_c3.hex_e3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_HcMultDSOfAll
import Theorems.hex_db.hex_12.Thm_Formalism_MainNotions_BridgeCPX_HCAdmDS_of_mult
import Theorems.hex_70.hex_c8.Thm_Formalism_MainNotions_BridgeCPX_kfin_smoothVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.admitted
open Formalism.MainNotions.S Formalism.REAL Formalism.MainNotions.BridgeCPX
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.L2.SG.Pf.admitted
theorem _root_.solution (h : HCMultDS) : Formalism.MainNotions.DiscreteSeriesInnerProducts.KFinSmooth :=
  fun _ _ _ _ _ _ _ _ _ hσ _ hv => kfin_smoothVec (HCAdmDS_of_mult h) hσ hv
end Formalism.L2.SG.Pf.admitted
