-- Prove2me | solution 1 for GlobalTheory.ParAtCompare.datAt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:16:49.602256+00:00
-- url     : https://prove2.me/submissions/db3457d3-0724-45bf-8d96-4a33dfa0a677

import Mathlib
import Definitions.hex_84.hex_a8.Def_Formalism_LocalToGlobal_ProjectiveLattices_CoreAt
import Definitions.hex_5f.hex_3f.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_HalfLevelCoefficients
import Definitions.hex_2a.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HalfOfPrimesIffLevelPb
import Theorems.hex_9d.hex_a9.Thm_Formalism_L2_Pj_datHolds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ParAtCompare
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke
namespace GlobalTheory.ParAtCompare
theorem _root_.solution (D : D7) : HalfLevelCoefficients.datAt D = datumAtLift D _ (datHolds D) := rfl
end GlobalTheory.ParAtCompare
