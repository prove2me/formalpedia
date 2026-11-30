-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.admissible_word_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:20:28.399166+00:00
-- url     : https://prove2.me/submissions/e6d2cf1a-65f2-42f8-acfc-bf51f70f8d92

import Definitions.hex_02.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_ExistsDominantTopWeightNonzero
import Definitions.hex_18.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_CardPathIndexWeightMemEqMulChoose
import Definitions.hex_3c.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_TorusComponentMemDominatedWeightPolynomials
import Definitions.hex_f9.hex_68.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_AdmissibleWordBasis
import Theorems.hex_66.hex_62.Thm_Formalism_MainNotions_G_ColumnFamilies_restOne
import Theorems.hex_20.hex_c5.Thm_Formalism_MainNotions_G_ColumnFamilies_firstLettersLowerSet_of_restWord_restOne
import Theorems.hex_44.hex_e4.Thm_Formalism_MainNotions_G_ColumnFamilies_restWord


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
theorem _root_.solution (D : Formalism.BasicNotions.D7) : Formalism.MainNotions.CovariantDegrees.FirstLettersLowerSet D := firstLettersLowerSet_of_restWord_restOne D restWord restOne
end Formalism.MainNotions.G.ColumnFamilies
