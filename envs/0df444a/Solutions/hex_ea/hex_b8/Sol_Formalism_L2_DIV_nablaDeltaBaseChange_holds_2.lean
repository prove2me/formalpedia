-- Prove2me | solution 2 for Formalism.L2.DIV.nablaDeltaBaseChange_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T20:55:56.261219+00:00
-- url     : https://prove2.me/submissions/37f5cd15-9456-4e2e-a475-3ebd310c01a1

import Definitions.hex_d0.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefModX
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
import Theorems.hex_6d.hex_fc.Thm_Formalism_L2_DIV_nabDelBaseChange_of
import Theorems.hex_4b.hex_54.Thm_Formalism_L2_DIV_deltaIndependence_holds
import Theorems.hex_8c.hex_86.Thm_Formalism_L2_DIV_nablaDeltaLocal_holds
import Theorems.hex_7c.hex_3e.Thm_Formalism_L2_DIV_nablaIndependence_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
namespace Formalism.L2.DIV
theorem _root_.solution : NabDelBaseChange :=
  nabDelBaseChange_of nablaIndependence_holds deltaIndependence_holds nablaDeltaLocal_holds
end Formalism.L2.DIV
