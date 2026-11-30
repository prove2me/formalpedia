-- Prove2me | solution 1 for GlobalTheory.simplyConnected_cov
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:29:49.988085+00:00
-- url     : https://prove2.me/submissions/31e901c5-582b-4594-b627-8d81997721de

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_1c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplyConnectedCover

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff ContinuousMap
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B : Set E}, SimplyConnectedSpace B → SimplyConnectedSpace (GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.cov B g) := by
  intro g E _ _ B hB
  haveI : ContractibleSpace (Set.univ : Set (Fin g → ℂ)) :=
    (convex_univ (𝕜 := ℝ)).contractibleSpace ⟨0, trivial⟩
  obtain ⟨h⟩ := ContractibleSpace.hequiv_unit (Set.univ : Set (Fin g → ℂ))
  have e : (GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.cov B g) ≃ₕ B :=
    (Homeomorph.Set.prod B (Set.univ : Set (Fin g → ℂ))).toHomotopyEquiv.trans
      (((ContinuousMap.HomotopyEquiv.refl B).prodCongr h).trans
        (Homeomorph.prodPUnit B).toHomotopyEquiv)
  exact e.simplyConnectedSpace
end GlobalTheory
