-- Prove2me | solution 1 for BaseChangeColon.evL_mul_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:02:34.570578+00:00
-- url     : https://prove2.me/submissions/70b23d82-3bd5-439e-a5d9-4318a13f8a15

import Mathlib
import Definitions.hex_27.hex_49.Def_Development_WeilBound_CoreStatements_IdealCycleValues_ProdMapToMultiset
import Theorems.hex_55.hex_f2.Thm_BaseChangeColon_evL_monomial
import Theorems.hex_64.hex_15.Thm_BaseChangeColon_evL_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open BaseChangeColon
noncomputable section
variable {σ σ' G : Type}
namespace BaseChangeColon
theorem _root_.solution (n : List G → ℝ) (hp : ∀ l l', l.Perm l' → n l = n l') (cls : σ → G)
    (H : MvPolynomial σ ℝ) (i : σ) (Q : List G) :
    evL (fun μ => n ((μ.toMultiset.map cls).toList ++ Q)) (H * X i) =
      evL (fun μ => n ((μ.toMultiset.map cls).toList ++ (cls i :: Q))) H := by
  rw [evL_mul n hp cls H (X i) Q, X, evL_monomial, one_mul]
  simp only [Finsupp.toMultiset_single, one_nsmul, Multiset.map_singleton, Multiset.toList_singleton,
    List.singleton_append]
end BaseChangeColon
