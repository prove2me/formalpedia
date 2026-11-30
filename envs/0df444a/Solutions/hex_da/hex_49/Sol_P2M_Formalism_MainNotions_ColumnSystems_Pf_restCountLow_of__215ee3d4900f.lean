-- Prove2me | solution 1 for P2M_Formalism_MainNotions_ColumnSystems_Pf_restCountLow_of__215ee3d4900f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:04:36.723048+00:00
-- url     : https://prove2.me/submissions/8a57b8e9-32a6-4a6f-b0bd-553e44892565

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_3d.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FirstCoefficientFacts
import Definitions.hex_29.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_LeAndHalfLeProdOneSubExpNegOfBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
import Definitions.hex_1f.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountLow
import Theorems.hex_d0.hex_ef.Thm_Formalism_MainNotions_ColumnSystems_Pf_restCountLow_of
import Theorems.hex_c7.hex_85.Thm_Formalism_MainNotions_ColumnSystems_Pf_restMatch_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Finset
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (hCD : ChainDimAt) (hT : RestTail) (hMU : RestMatchUp) (hML : RestMatchLow) : RestCountLow := by
  exact restCountLow_of hT (restMatch_of hCD hMU hML)
end Formalism.MainNotions.ColumnSystems.Pf
