-- Prove2me | solution 1 for LateralTheory.E.LeafGlueIsProperPf.lft
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:38:49.503806+00:00
-- url     : https://prove2.me/submissions/06961bbc-c165-4c57-a15c-427710d45021

import Definitions.hex_0a.hex_2c.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueProperPf
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Definitions.hex_18.hex_32.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueIsProperPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafGlueProperPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafGlueIsProperPf
variable {Ω L : Type} [Field Ω] [Field L] [Algebra Ω L] {A B : Subalgebra Ω L} {u : L}
set_option backward.isDefEq.respectTransparency false
namespace LateralTheory.E.LeafGlueIsProperPf
theorem _root_.solution (h : GH Ω L A B u) {hAD hBD} (G : Glued Ω L A B (Dr Ω A u) hAD hBD) :
    LocallyOfFiniteType G.c0 := by
  refine IsZariskiLocalAtSource.of_openCover (P := @AlgebraicGeometry.LocallyOfFiniteType) (cov G) ?_
  intro b
  cases b
  · show LocallyOfFiniteType (G.iB ≫ G.c0)
    rw [G.hcB, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr h.2.2.2.2.1
  · show LocallyOfFiniteType (G.iA ≫ G.c0)
    rw [G.hcA, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr h.2.2.2.1
end LateralTheory.E.LeafGlueIsProperPf
