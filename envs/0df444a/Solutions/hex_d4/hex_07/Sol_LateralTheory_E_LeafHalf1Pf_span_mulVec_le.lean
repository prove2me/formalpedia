-- Prove2me | solution 1 for LateralTheory.E.LeafHalf1Pf.span_mulVec_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:59:27.414758+00:00
-- url     : https://prove2.me/submissions/3c53b971-b3ae-443a-9a84-88e82ccd86ed

import Definitions.hex_3c.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeomPfLoc
import Definitions.hex_26.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_UnimodularBlockEqToHomValEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.D2 LateralTheory.E.LeafGeomPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafHalf1Pf
namespace LateralTheory.E.LeafHalf1Pf
theorem _root_.solution {m k : ℕ} {A : Type} [CommRing A] (M : Matrix (Fin m) (Fin k) A) (v : Fin k → A) :
    Ideal.span (Set.range (M.mulVec v)) ≤ Ideal.span (Set.range v) := by
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  show ∑ j, M i j * v j ∈ _
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
end LateralTheory.E.LeafHalf1Pf
