-- Prove2me | Theorems.hex_2a.hex_58.Thm_GlobalTheory_Obs_Model_shPre_isFun_iff
-- name    : GlobalTheory.Obs.Model.shPre_isFun_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:27:12.526134+00:00
-- url     : https://prove2.me/theorems/2a58b156-5b47-5cf9-8bce-b8c2ff9c5515
-- title:
--   Model: sh Pre is Fun iff
-- statement:
--   The Model construction uses the sh Pre is Fun iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsOb1NeZero.lean#L262-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsOb1NeZero.lean#L262-L269

import Mathlib
import Definitions.hex_58.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveStructureSheafDegTwoVanish
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsOb1NeZero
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

theorem GlobalTheory.Obs.Model.shPre_isFun_iff (c : ∀ T T' : C, (T ⟶ T') → I) : (shPre hs hk c).IsFun ↔
    ∀ ⦃T T' T'' : C⦄ (a : T ⟶ T') (b : T' ⟶ T''), c _ _ (a ≫ b) = c _ _ a + c _ _ b := by sorry
