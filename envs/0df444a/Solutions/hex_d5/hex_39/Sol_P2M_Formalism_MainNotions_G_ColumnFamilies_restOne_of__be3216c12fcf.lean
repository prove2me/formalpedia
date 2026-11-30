-- Prove2me | solution 1 for P2M_Formalism_MainNotions_G_ColumnFamilies_restOne_of__be3216c12fcf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:38:16.061567+00:00
-- url     : https://prove2.me/submissions/ad15a410-539a-4a16-9d38-54f8c5828ce8

import Definitions.hex_61.hex_c1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_RestSplit
import Definitions.hex_18.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_CardPathIndexWeightMemEqMulChoose
import Theorems.hex_6c.hex_c5.Thm_Formalism_MainNotions_G_ColumnFamilies_restOne_of
import Theorems.hex_a3.hex_1e.Thm_Formalism_MainNotions_G_ColumnFamilies_restSplit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.InvariantFactorPaths.GelfandTsetlinBases
variable {n : ℕ}
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (hW : RestWord) (hT : RestTop) : RestOne := restOne_of hW hT restSplit
end Formalism.MainNotions.G.ColumnFamilies
