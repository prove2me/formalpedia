-- Prove2me | solution 1 for LateralTheory.E.HalfDegreeVanishing.secondBlockUnimodularLocus_inclusion_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:54:04.892136+00:00
-- url     : https://prove2.me/submissions/6798195b-c288-4757-89bd-dd4b5131eead

import Definitions.hex_10.hex_14.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeomPf
import Definitions.hex_5a.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_HalfDegreeVanishing_SecondBlockUnimodularLocusInclusionMono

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
open LateralTheory LateralTheory.E LateralTheory.E.HalfDegreeVanishing
variable {E : Spc} {a b : ℕ} (V : E ⟶ ofCat (glCat a)) (W : E ⟶ ofCat (glCat b))
namespace LateralTheory.E.HalfDegreeVanishing
theorem _root_.solution : Mono (f2 V W) := by
  refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun n => ?_
  refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun X => ?_
  rw [mono_iff_injective]
  intro x y h
  exact Subtype.ext h
end LateralTheory.E.HalfDegreeVanishing
