-- Prove2me | Theorems.hex_2b.hex_9b.Thm_GlobalTheory_MulUnramified_eq_one_of_pow_eq_one_thick_affine
-- name    : GlobalTheory.MulUnramified.eq_one_of_pow_eq_one_thick_affine
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T22:37:32.480079+00:00
-- url     : https://prove2.me/theorems/2b9b466e-d471-488e-bec3-bf59724aa5d6
-- title:
--   Mul Unramified: eq one of pow eq one thick affine
-- statement:
--   The Mul Unramified construction uses the eq one of pow eq one thick affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GrpObjEqOneOfPowEqOneOfSqZeroTrivial.lean#L10-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GrpObjEqOneOfPowEqOneOfSqZeroTrivial.lean#L10-L56

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_ba.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FormallyUnramifiedMulN
import Definitions.hex_a5.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpObjEqOneOfPowEqOneOfSqZeroTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.MulUnramified

theorem GlobalTheory.MulUnramified.eq_one_of_pow_eq_one_thick_affine (C C₀ : Type) [CommRing C] [CommRing C₀] (π : C →+* C₀)
    (hπ : Function.Surjective π) (hsq : RingHom.ker π ^ 2 = 0) (G : Over (Sp C)) [GrpObj G] (n : ℕ)
    (hn : IsUnit (n : C)) (R : CommRingCat.{0}) (g : Spec R ⟶ Sp C) (z : Over.mk g ⟶ G)
    (hz : ∀ (T₀ : Over (Sp C₀)) (j : Over.mk (T₀.hom ≫ spMap π) ⟶ Over.mk g), j ≫ z = 1)
    (hzn : z ^ n = 1) : z = 1 := by sorry
