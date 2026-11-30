-- Prove2me | solution 1 for Formalism.MainNotions.Ext.stmt_beW_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:04:54.928359+00:00
-- url     : https://prove2.me/submissions/faf05b12-226c-485f-b456-06e84dc9f519

import Definitions.hex_ec.hex_96.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_CoefWfZero
import Definitions.hex_90.hex_b9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FglPtW
import Definitions.hex_f4.hex_03.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtPhDualWHolds
import Theorems.hex_49.hex_bd.Thm_Formalism_MainNotions_Ext_addPtW_holds
import Theorems.hex_93.hex_bb.Thm_Formalism_MainNotions_Ext_mulPtW_holds
import Theorems.hex_f1.hex_11.Thm_Formalism_MainNotions_Ext_beW_of
import Theorems.hex_bf.hex_23.Thm_Formalism_MainNotions_Ext_okp_swap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext
namespace Formalism.MainNotions.Ext
theorem _root_.solution (D : Formalism.BasicNotions.D7) : Formalism.MainNotions.GL3Theta.StatementBilinearWitt D :=
  beW_of addPtW_holds mulPtW_holds D fun _ _ _ _ hα => by apply okp_swap; exact hα
end Formalism.MainNotions.Ext
