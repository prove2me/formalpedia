-- Prove2me | Theorems.hex_0a.hex_55.Thm_UpperTheory_nerve_affine_representable
-- name    : UpperTheory.nerve_affine_representable
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:55:23.344412+00:00
-- url     : https://prove2.me/theorems/0a55c858-d8ab-510f-bd3b-3d65187d8604
-- title:
--   Upper Theory: nerve affine representable
-- statement:
--   The Upper Theory construction uses the nerve affine representable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/NerveAffineRepresentable.lean#L166-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/NerveAffineRepresentable.lean#L166-L175

import Mathlib
import Definitions.hex_24.hex_69.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BothToSecondRelation
import Definitions.hex_58.hex_e8.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_RepresentedByUnits
import Definitions.hex_01.hex_2e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_NerveAffineRepresentable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E6Cut UpperTheory.Aff
open UpperTheory.LevelRep

theorem UpperTheory.nerve_affine_representable :
    ∀ (D : Type) [CommRing D] (d : ℕ) (n : SimplexCategoryᵒᵖ), ∃ (Y : Scheme.{0}) (_ : D →+* Γ(Y, ⊤)) (φ : (CN (Vec D d)).obj n ⟶ yoneda.obj Y), ∀ T : Scheme.{0}, IsAffine T → Function.Bijective (φ.app (op T)) := by sorry
