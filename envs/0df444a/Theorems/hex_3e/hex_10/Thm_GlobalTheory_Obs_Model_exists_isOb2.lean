-- Prove2me | Theorems.hex_3e.hex_10.Thm_GlobalTheory_Obs_Model_exists_isOb2
-- name    : GlobalTheory.Obs.Model.exists_isOb2
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:55:14.076133+00:00
-- url     : https://prove2.me/theorems/3e10a0a1-a80b-58e4-a909-2d01ed3b0820
-- title:
--   Model: exists is Ob2
-- statement:
--   The Model construction uses the exists is Ob2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsOb1NeZero.lean#L300-L319
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsOb1NeZero.lean#L300-L319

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
include hI

theorem GlobalTheory.Obs.Model.exists_isOb2 (c : ∀ T T' : C, (T ⟶ T') → I) (α : Aug I π R₁) :
    ∃ z, (shPre hs hk c).IsOb2 α (dX R₀ C) z := by sorry
