-- Prove2me | Theorems.hex_16.hex_b8.Thm_GlobalTheory_T_finrank_balancedSymmIntBilinForms_eq
-- name    : GlobalTheory.T.finrank_balancedSymmIntBilinForms_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T01:46:34.713248+00:00
-- url     : https://prove2.me/theorems/16b87d78-da64-5f48-bd5c-7cfa7a6780f1
-- title:
--   T: finrank balanced Symm Int Bilin Forms eq
-- statement:
--   The T construction uses the finrank balanced Symm Int Bilin Forms eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankBalancedSymmIntBilinFormsEqStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankBalancedSymmIntBilinFormsEqStatement.lean#L10-L11

import Mathlib
import Definitions.hex_57.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankBalancedSymmIntBilinFormsEq
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_c4.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankBalancedSymmIntBilinFormsEqStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finrank_balancedSymmIntBilinForms_eq : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Free ℤ X] [Module.Finite ℤ X], Module.finrank ℤ (balForms H.bar X) = Module.finrank ℚ E / 2 * Module.finrank (𝓞 E) X * Module.finrank (𝓞 E) X := by sorry
