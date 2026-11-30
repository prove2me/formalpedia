-- Prove2me | Theorems.hex_3a.hex_c6.Thm_UpperTheory_Cb_ConeDifferentials_Qh_gen
-- name    : UpperTheory.Cb.ConeDifferentials.Qh_gen
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:59:01.139199+00:00
-- url     : https://prove2.me/theorems/3ac6140c-fd7d-56b5-a675-6155d1e3674c
-- title:
--   Cone Differentials: Qh gen
-- statement:
--   The Cone Differentials construction uses the Qh gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HocolimAugmentationInjectiveOfPurityInputs.lean#L223-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HocolimAugmentationInjectiveOfPurityInputs.lean#L223-L225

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
variable {J : Type} [Preorder J] (Z : J ⥤ PSh) {T W : Scheme.{0}ᵒᵖ} (f : T ⟶ W) {R : Type} [CommRing R]
  {Y : Type} (π : ∀ n, Sx (hoc Z) n T → Y) (e : Y → (Z.flip.obj W).Elements)

theorem UpperTheory.Cb.ConeDifferentials.Qh_gen {P : PSh} (e : P.obj T → (Z.flip.obj W).Elements) (y : P.obj T) :
    Qh (R := R) Z (T := T) e (gen (disc.obj P) 0 T y) = gen (hoc Z) 0 W (pt Z (e y)) := by sorry
