-- Prove2me | solution 1 for LateralTheory.DivDb.FinPolyPf.eq_of_roots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:52:59.959874+00:00
-- url     : https://prove2.me/submissions/652c80d6-5cac-4b7d-b4ff-23a5c4dbf858

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_7e.hex_74.Def_Development_EtaleCohomology_DivisorCycles_FinPolyPf
import Theorems.hex_dd.hex_58.Thm_LateralTheory_DivDb_FinPolyPf_card_roots_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.FinPolyPf
variable {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
namespace LateralTheory.DivDb.FinPolyPf
theorem _root_.solution (x : Matrix (Fin n) (Fin n) K) (P : K[X]) (hm : P.Monic)
    (h : x.charpoly.roots = P.roots) : x.charpoly = P := by
  rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Matrix.charpoly_monic x) (card_roots_eq _),
    ← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm (card_roots_eq _), h]
end LateralTheory.DivDb.FinPolyPf
