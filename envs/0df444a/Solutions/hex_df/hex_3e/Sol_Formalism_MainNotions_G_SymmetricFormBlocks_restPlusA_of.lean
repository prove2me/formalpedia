-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.restPlusA_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:00:49.797724+00:00
-- url     : https://prove2.me/submissions/b6bb277d-b7a1-4a33-910b-72819e5298a3

import Definitions.hex_80.hex_75.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestRankLProved
import Definitions.hex_8c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestPlusAOf
import Theorems.hex_be.hex_8d.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_plusA_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset
variable (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst)
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (CM : ℝ) (h : RestPlusAWI C0 CE1 CE2 X CM) : RestPlusA C0 CE1 CE2 X CM := by
  intro dl hdl aTop ha x hx
  exact plusA_of X.p (r := X.r) (gB C0 CE1 CE2 X aTop 0 x.1) x.2.1 x.2.2 _ (h dl hdl aTop ha x hx)
end Formalism.MainNotions.G.SymmetricFormBlocks
