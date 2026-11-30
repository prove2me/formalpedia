-- Prove2me | Theorems.hex_12.hex_9c.Thm_UpperTheory_Cb_ConeDifferentials_cone_congr
-- name    : UpperTheory.Cb.ConeDifferentials.cone_congr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:58:45.910152+00:00
-- url     : https://prove2.me/theorems/129cbde4-a3b3-581f-b3ec-733133b15533
-- title:
--   Cone Differentials: cone congr
-- statement:
--   The Cone Differentials construction uses the cone congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HocolimAugmentationInjectiveOfPurityInputs.lean#L127-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HocolimAugmentationInjectiveOfPurityInputs.lean#L127-L132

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
variable {J : Type} [Preorder J] (Z : J ⥤ PSh) {T W : Scheme.{0}ᵒᵖ} (f : T ⟶ W)
  {Y : Type} (π : ∀ n, Sx (hoc Z) n T → Y) (e : Y → (Z.flip.obj W).Elements)

theorem UpperTheory.Cb.ConeDifferentials.cone_congr {n : ℕ} {x x' : Sx (hoc Z) n W} {a a' : (Z.flip.obj W).Elements} (hx : x = x') (ha : a = a')
    (φ : a ⟶ (ch Z x).obj 0) (φ' : a' ⟶ (ch Z x').obj 0) : cone Z x a φ = cone Z x' a' φ' := by sorry
