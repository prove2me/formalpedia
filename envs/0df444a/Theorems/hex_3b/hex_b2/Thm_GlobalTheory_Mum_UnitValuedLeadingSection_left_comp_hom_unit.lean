-- Prove2me | Theorems.hex_3b.hex_b2.Thm_GlobalTheory_Mum_UnitValuedLeadingSection_left_comp_hom_unit
-- name    : GlobalTheory.Mum.UnitValuedLeadingSection.left_comp_hom_unit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T07:46:01.045863+00:00
-- url     : https://prove2.me/theorems/3bb2ccd5-bf8f-5100-b08b-eb681d1ce6f4
-- title:
--   Unit Valued Leading Section: left comp hom unit
-- statement:
--   The Unit Valued Leading Section construction uses the left comp hom unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TauDiagEqUnitMulPsiSq.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TauDiagEqUnitMulPsiSq.lean#L14-L16

import Mathlib
import Definitions.hex_47.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValSectionUnit
import Definitions.hex_ef.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TauDiagEqUnitMulPsiSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.Mum.E8Ring
open GlobalTheory.Mum.UnitValuedLeadingSection
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.UnitValuedLeadingSection

theorem GlobalTheory.Mum.UnitValuedLeadingSection.left_comp_hom_unit {R : Type} [CommRing R] {B : Over (Spec (CommRingCat.of R))}
    (s : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ B) : s.left ≫ B.hom = 𝟙 _ := by sorry
