-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.admissible_lowerSet_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:20:40.13947+00:00
-- url     : https://prove2.me/submissions/d3ccc681-55b7-4080-8134-f4624a7a63e2

import Definitions.hex_51.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SaturatedLowerSetSpanOfLowerSetTypesSpan
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Definitions.hex_3b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_AdmissibleLowerSetSpan
import Theorems.hex_ef.hex_9c.Thm_Formalism_MainNotions_G_ColumnFamilies_lower_set_types_span
import Theorems.hex_93.hex_1e.Thm_Formalism_MainNotions_G_ColumnFamilies_saturatedLowerSetSpan_of_lowerSetTypesSpan


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (D : Formalism.BasicNotions.D7) : Formalism.MainNotions.CovariantDegrees.SaturatedLowerSetSpan D := saturatedLowerSetSpan_of_lowerSetTypesSpan D (lower_set_types_span D)
end Formalism.MainNotions.G.ColumnFamilies
