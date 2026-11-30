-- Prove2me | solution 1 for LateralTheory.E.LeafDiscPf.chainsMap_degreeZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:09:57.653448+00:00
-- url     : https://prove2.me/submissions/587435d8-1eb9-4c5c-a02c-1ef03753d196

import Definitions.hex_a7.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafLevelPf
import Definitions.hex_b8.hex_e2.Def_Development_EtaleCohomology_EtaleSheaves_LeafDiscPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC HomologicalComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.LeafDiscPf
variable (R : Type) [CommRing R]
namespace LateralTheory.E.LeafDiscPf
theorem _root_.solution {E E' : Spc} (h : E ⟶ E') : ((chains R).map h).f 0 =
    (chainsXIso R E 0).hom ≫ (free R).map (h.app (op (SimplexCategory.mk 0))) ≫ (chainsXIso R E' 0).inv := by
  exact HomologicalComplex.extendMap_f ((chainsN R).map h) ComplexShape.embeddingDownNat (i := 0) rfl
end LateralTheory.E.LeafDiscPf
