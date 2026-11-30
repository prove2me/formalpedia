-- Prove2me | solution 1 for GlobalTheory.residueFieldMap_surjective_of_isClosedImmersion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:29:44.803801+00:00
-- url     : https://prove2.me/submissions/d52ee82a-e6e2-4837-83d9-638a4a52a6ab

import Mathlib
import Definitions.hex_b0.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedImmersionResidueFieldSurjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution
    (X Y : AlgebraicGeometry.Scheme.{0}) (i : X ⟶ Y) [AlgebraicGeometry.IsClosedImmersion i]
    (x : X) : Function.Surjective (i.residueFieldMap x).hom := by
  have h1 : Function.Surjective (i.stalkMap x).hom := i.stalkMap_surjective x
  have h2 : Function.Surjective (X.residue x).hom := X.residue_surjective x
  have h3 : Function.Surjective (Y.residue (i x) ≫ i.residueFieldMap x).hom := by
    rw [Scheme.residue_residueFieldMap]
    exact h2.comp h1
  exact Function.Surjective.of_comp (g := (Y.residue (i x)).hom) h3
end GlobalTheory
