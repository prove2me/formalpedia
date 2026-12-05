-- Prove2me | solution 1 for Formalism.L2.SG.Pf.PCount.partnerCount_of_integral
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:39:55.547908+00:00
-- url     : https://prove2.me/submissions/04c7d8f8-6cce-465a-add5-37f45b61d675

import Definitions.hex_49.hex_7f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountOfShUnit
import Definitions.hex_13.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountOfIntegral
import Theorems.hex_5d.hex_78.Thm_Formalism_L2_SG_Pf_PCount_partnerCount_of_shUnit
import Theorems.hex_83.hex_25.Thm_Formalism_L2_SG_Pf_PCount_shUnit_holds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PCount
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc
theorem solution {D : Formalism.BasicNotions.D7} (Zd : LocDat D) (hT2 : Formalism.MainNotions.ThinScalesBound.T2 D) (hI : IntGenP Zd)
    (hB : BridgeBA) : PartnerIsomorphismCount Zd := by
  exact partnerCount_of_shUnit Zd hT2 hI (shUnit_holds D) hB
