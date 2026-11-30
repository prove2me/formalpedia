-- Prove2me | solution 1 for UpperTheory.Cb.StagedBaseChange.descMap_isPullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:32:25.472226+00:00
-- url     : https://prove2.me/submissions/36b06f54-4a9a-4170-8b8f-ee4883c33cbc

import Mathlib
import Definitions.hex_5d.hex_74.Def_Development_EtaleCohomology_EtaleSheaves_LeafInclPiecePf
import Definitions.hex_92.hex_6c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LimitOfCofilteredAffineBaseChangeSquares
import Definitions.hex_28.hex_f5.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LimitCompactOfCofilteredCartesianAffineTransitio
import Definitions.hex_50.hex_f2.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_IsOpenImmersionInclusionOfPiecewise
import Theorems.hex_40.hex_88.Thm_UpperTheory_Cb_StagedBaseChange_lvl_isPullback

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
variable {R R1 : Subalgebra k Ω} (h1 : R ≤ R1) {DU DW : Scheme.{0}} (qU : DU ⟶ Sp R) (qW : DW ⟶ Sp R)
  (ψ : pullback qW (incl h1) ⟶ pullback qU (incl h1))
  (hψ : ψ ≫ pullback.snd qU (incl h1) = pullback.snd qW (incl h1))
namespace UpperTheory.Cb.StagedBaseChange
theorem _root_.solution {A B : Subalgebra k Ω} (hA : R ≤ A) (hB : R ≤ B) (h1A : R1 ≤ A) (h1B : R1 ≤ B)
    (hAB : A ≤ B) :
    IsPullback (lvl hA hB hAB qW) (descMap h1 hB h1B qU qW ψ hψ) (descMap h1 hA h1A qU qW ψ hψ)
      (lvl hA hB hAB qU) := by
  refine IsPullback.of_bot (v₂₁ := pullback.snd qU (incl hB)) (v₂₂ := pullback.snd qU (incl hA)) (h₃₁ := incl hAB)
    ?_ (descMap_lvl h1 qU qW ψ hψ hA hB h1A h1B hAB) (lvl_isPullback hA hB hAB qU)
  rw [descMap_snd, descMap_snd]
  exact lvl_isPullback hA hB hAB qW
end UpperTheory.Cb.StagedBaseChange
