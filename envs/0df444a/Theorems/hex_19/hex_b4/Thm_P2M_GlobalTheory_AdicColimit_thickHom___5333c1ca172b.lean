-- Prove2me | Theorems.hex_19.hex_b4.Thm_P2M_GlobalTheory_AdicColimit_thickHom___5333c1ca172b
-- name    : P2M_GlobalTheory_AdicColimit_thickHom___5333c1ca172b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T06:36:30.365916+00:00
-- url     : https://prove2.me/theorems/19b460f6-2842-479d-8f00-d1b7a9f59798
-- title:
--   P2 M Global Theory Adic Colimit thick Hom   5333c1ca172b: P2 M Global Theory Adic Colimit thick Hom   5333c1ca172b
-- statement:
--   The P2 M Global Theory Adic Colimit thick Hom   5333c1ca172b construction uses the P2 M Global Theory Adic Colimit thick Hom   5333c1ca172b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsAdicColimitOfFactor.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsAdicColimitOfFactor.lean#L41-L43

import Mathlib
import Definitions.hex_26.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegUnif
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_77.hex_11.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicColimitOfFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AdicColimit
variable {R : Type} [CommRing R] (I : Ideal R)

theorem P2M_GlobalTheory_AdicColimit_thickHom___5333c1ca172b (e : ℕ) {T' T : Over (Spec (CommRingCat.of R))} (r : T' ⟶ T) :
    thickHom I e r ≫ thickι I e T = thickι I e T' ≫ r.left := by sorry

alias «GlobalTheory».«AdicColimit».«thickHom_ι» := P2M_GlobalTheory_AdicColimit_thickHom___5333c1ca172b
