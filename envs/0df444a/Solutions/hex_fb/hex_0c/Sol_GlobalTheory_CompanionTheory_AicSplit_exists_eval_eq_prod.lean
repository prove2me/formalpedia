-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AicSplit.exists_eval_eq_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:53:29.230154+00:00
-- url     : https://prove2.me/submissions/dbd6d7b5-f498-4d4e-bf47-470078c59936

import Mathlib
import Definitions.hex_b9.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEvalEqProdOfNatDegreeEq
import Theorems.hex_f8.hex_4c.Thm_GlobalTheory_CompanionTheory_AicSplit_exists_eval_eq_prod_of_natDegree_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AicSplit
open Polynomial
namespace GlobalTheory.CompanionTheory.AicSplit
theorem _root_.solution (B : Type) [CommRing B]
    (hB : ∀ p : Polynomial B, p.Monic → 0 < p.natDegree → ∃ a, p.eval a = 0)
    (P : Polynomial B) (hP : P.Monic) :
    ∃ b : Fin P.natDegree → B, ∀ a : B, P.eval a = ∏ j, (a - b j) :=
  exists_eval_eq_prod_of_natDegree_eq hB P.natDegree P hP rfl
end GlobalTheory.CompanionTheory.AicSplit
