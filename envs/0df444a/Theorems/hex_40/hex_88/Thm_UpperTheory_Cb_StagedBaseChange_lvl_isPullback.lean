-- Prove2me | Theorems.hex_40.hex_88.Thm_UpperTheory_Cb_StagedBaseChange_lvl_isPullback
-- name    : UpperTheory.Cb.StagedBaseChange.lvl_isPullback
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:24:40.454605+00:00
-- url     : https://prove2.me/theorems/40882d86-c500-592d-8b0e-4ba5b353d425
-- title:
--   Staged Base Change: lvl is Pullback
-- statement:
--   The Staged Base Change construction uses the lvl is Pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/IsOpenImmersionInclusionOfPiecewise.lean#L83-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/IsOpenImmersionInclusionOfPiecewise.lean#L83-L89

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

theorem UpperTheory.Cb.StagedBaseChange.lvl_isPullback {A B D0 : Subalgebra k Ω} (hA : D0 ≤ A) (hB : D0 ≤ B) (hAB : A ≤ B)
    {D : Scheme.{0}} (q : D ⟶ Sp D0) :
    IsPullback (lvl hA hB hAB q) (pullback.snd q (incl hB)) (pullback.snd q (incl hA)) (incl hAB) := by sorry
