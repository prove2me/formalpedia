-- Prove2me | solution 1 for UpperTheory.Cb.StagedBaseChange.bcLift_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:32:22.280111+00:00
-- url     : https://prove2.me/submissions/32850183-6f60-4321-9c59-0871f3a75aaa

import Mathlib
import Definitions.hex_5d.hex_74.Def_Development_EtaleCohomology_EtaleSheaves_LeafInclPiecePf
import Definitions.hex_92.hex_6c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LimitOfCofilteredAffineBaseChangeSquares
import Definitions.hex_28.hex_f5.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LimitCompactOfCofilteredCartesianAffineTransitio
import Definitions.hex_50.hex_f2.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_IsOpenImmersionInclusionOfPiecewise

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafDescendFPPf
  LateralTheory.E.LeafObjFPPf LateralTheory.E.LeafObjGluePf LateralTheory.E.LeafInclDescendPf LateralTheory.E.LeafInclPiecePf
open UpperTheory UpperTheory.Cb UpperTheory.Cb.StagedBaseChange
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
namespace UpperTheory.Cb.StagedBaseChange
theorem _root_.solution {R A : Subalgebra k Ω} (h : R ≤ A) {Y D : Scheme.{0}} {g : Y ⟶ Sp Ω} {q : D ⟶ Sp R} {v : Y ⟶ D}
    (w : v ≫ q = g ≫ toR R) : bcLift h w ≫ pullback.fst q (incl h) = v :=
  pullback.lift_fst _ _ _
end UpperTheory.Cb.StagedBaseChange
