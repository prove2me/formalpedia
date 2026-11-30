-- Prove2me | solution 1 for GlobalTheory.T.exists_ringHom_spec_factor_fromSpec_of_closedPoint_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:25:02.791805+00:00
-- url     : https://prove2.me/submissions/06a3a8aa-7b3d-4f2f-858e-1f5a1d69f3fb

import Mathlib
import Definitions.hex_f8.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecLocalHomFactorsAffineOpen
import Mathlib
import Definitions.hex_48.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecLocalHomFactorsAffineOpenStatement
import Theorems.hex_7c.hex_52.Thm_GlobalTheory_spec_local_hom_factors_affineOpen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Scheme.{0}) (V : X.Opens) (hV : IsAffineOpen V) (A : Type) [CommRing A] [IsLocalRing A]
    (f : Spec (CommRingCat.of A) ⟶ X), f (IsLocalRing.closedPoint A) ∈ V →
    ∃ g : Γ(X, V) →+* A, f = Spec.map (CommRingCat.ofHom g) ≫ hV.fromSpec := by
  first | exact @GlobalTheory.spec_local_hom_factors_affineOpen | exact GlobalTheory.spec_local_hom_factors_affineOpen | (intros; apply GlobalTheory.spec_local_hom_factors_affineOpen <;> assumption)
end _root_.GlobalTheory.T
