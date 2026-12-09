-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.stmtEExt_of_rawTail1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T18:41:17.962508+00:00
-- url     : https://prove2.me/submissions/7d950b3f-1c71-4517-90f4-936c55a6ef69

import Definitions.hex_51.hex_ee.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio
import Definitions.hex_ad.hex_28.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_SegFormZeroRight
import Definitions.hex_d0.hex_b9.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_TestFlat
import Definitions.hex_5d.hex_19.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Beyond44OfRestRawTail
import Definitions.hex_e7.hex_13.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PairedLiftAtOfIdentity
import Definitions.hex_fe.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_GTheta
import Definitions.hex_15.hex_3e.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_OPlusAtOf
import Definitions.hex_fe.hex_c3.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_KeyOne
import Definitions.hex_40.hex_ba.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_KeyMinorDvd
import Definitions.hex_18.hex_52.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PsiRes0Ne
import Definitions.hex_41.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_BFFinal
import Definitions.hex_9c.hex_98.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity
import Theorems.hex_64.hex_2a.Thm_Formalism_MainNotions_ColumnSystems_Pf_witt_identification_of_admitted
import Theorems.hex_20.hex_74.Thm_Formalism_MainNotions_ColumnSystems_Pf_restForm
import Theorems.hex_dc.hex_4a.Thm_Formalism_MainNotions_ColumnSystems_Pf_paired_lifts_of_identity
import Theorems.hex_e8.hex_69.Thm_Formalism_MainNotions_ColumnSystems_Pf_stmtEExt_of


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
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {D : Formalism.BasicNotions.D7} (h : admitted D → RestRawTail1) : ExtendedClosedForm D :=
  stmtEExt_of fun hA => paired_lifts_of_identity (witt_identification_of_admitted hA) (h hA) (restForm D)
end Formalism.MainNotions.ColumnSystems.Pf
