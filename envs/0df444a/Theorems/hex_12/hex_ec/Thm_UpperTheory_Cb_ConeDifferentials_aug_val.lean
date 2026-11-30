-- Prove2me | Theorems.hex_12.hex_ec.Thm_UpperTheory_Cb_ConeDifferentials_aug_val
-- name    : UpperTheory.Cb.ConeDifferentials.aug_val
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:58:50.001657+00:00
-- url     : https://prove2.me/theorems/12ecf3f4-19b2-5d41-bddf-fdcad53476ad
-- title:
--   Cone Differentials: aug val
-- statement:
--   The Cone Differentials construction uses the aug val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HocolimAugmentationInjectiveOfPurityInputs.lean#L292-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HocolimAugmentationInjectiveOfPurityInputs.lean#L292-L295

import Mathlib
import Definitions.hex_83.hex_c0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugInjPf
import Definitions.hex_3a.hex_5c.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_HocolimAugmentationInjectiveOfPurityInputs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.CohomologicalPurity.TubeCut
open UpperTheory UpperTheory.Cb UpperTheory.Cb.ConeDifferentials
variable {R : Type} [CommRing R]

theorem UpperTheory.Cb.ConeDifferentials.aug_val {J : Type} [Preorder J] (D : J ⥤ Scheme.{0}) {X : Scheme.{0}} (c : ∀ j, D.obj j ⟶ X)
    (hc : Coc (D ⋙ yoneda) fun j => yoneda.map (c j)) {T : Scheme.{0}ᵒᵖ} {n : ℕ} (s : Sx (hoc (D ⋙ yoneda)) n T) :
    pa (D ⋙ yoneda) (aug _ hc) T n s =
      (show T.unop ⟶ D.obj ((ch _ s).obj 0).1 from ((ch _ s).obj 0).2) ≫ c ((ch _ s).obj 0).1 := by sorry
