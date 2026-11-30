-- Prove2me | Theorems.hex_17.hex_03.Thm_GlobalTheory_Obs_Model_exists_isOb1_ne_zero
-- name    : GlobalTheory.Obs.Model.exists_isOb1_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:55:12.472996+00:00
-- url     : https://prove2.me/theorems/1703daed-647c-510e-8540-230b8d1efc66
-- title:
--   Model: exists is Ob1 ne zero
-- statement:
--   The Model construction uses the exists is Ob1 ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsOb1NeZero.lean#L323-L349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsOb1NeZero.lean#L323-L349

import Mathlib
import Definitions.hex_58.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveStructureSheafDegTwoVanish
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsOb1NeZero
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Obs GlobalTheory.Obs.Model
open Polynomial
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {π : R →+* R₀} {R₁ : Type} [CommRing R₁] [Algebra R₀ R₁]
variable (hI : I ^ 2 = 0) (hs : Function.Surjective π) (hk : RingHom.ker π = I)
variable {C : Type} [Category.{0} C]
include hI hs hk

theorem GlobalTheory.Obs.Model.exists_isOb1_ne_zero {i : I} (hi : i ≠ 0) (α : Aug I π R₁) :
    ∃ (L L' : Pre I π (lineF R₀ (SingleObj (Multiplicative I)))) (l : ∀ T, L.B T →ₐ[R] L'.B T) (z : CatCoh.H1 _),
      L.IsFun ∧ L'.IsFun ∧ L.IsLift L' (CoefMap.id _) l ∧ L.IsOb1 L' (CoefMap.id _) l α (dX R₀ _) z ∧ z ≠ 0 := by sorry
