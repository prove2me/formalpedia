-- Prove2me | solution 1 for LateralTheory.E.LeafPrimCoverPf.ff_adjoin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:34:16.620905+00:00
-- url     : https://prove2.me/submissions/89b73d88-d34c-413a-9b36-000899704926

import Definitions.hex_16.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_LeafOneSpecPf
import Definitions.hex_c0.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafPrimCoverPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Polynomial GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafPrimCoverPf
namespace LateralTheory.E.LeafPrimCoverPf
theorem _root_.solution (A : Type) [CommRing A] [Nontrivial A] (q : ℕ) [NeZero q] :
    Module.FaithfullyFlat A (AdjoinRoot (cyclotomic q A)) := by
  let b := AdjoinRoot.powerBasisAux' (cyclotomic.monic q A)
  have hpos : 0 < (cyclotomic q A).natDegree := by
    rw [natDegree_cyclotomic]; exact Nat.totient_pos.2 (Nat.pos_of_neZero q)
  have : Nonempty (Fin (cyclotomic q A).natDegree) := ⟨⟨0, hpos⟩⟩
  exact Module.FaithfullyFlat.of_linearEquiv _ _ b.repr
end LateralTheory.E.LeafPrimCoverPf
