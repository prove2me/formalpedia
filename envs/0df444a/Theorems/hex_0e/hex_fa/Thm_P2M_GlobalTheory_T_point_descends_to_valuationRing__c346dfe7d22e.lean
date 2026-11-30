-- Prove2me | Theorems.hex_0e.hex_fa.Thm_P2M_GlobalTheory_T_point_descends_to_valuationRing__c346dfe7d22e
-- name    : P2M_GlobalTheory_T_point_descends_to_valuationRing__c346dfe7d22e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:14:43.724296+00:00
-- url     : https://prove2.me/theorems/0efa707c-6ca4-59ad-b97e-dda4c03ee1fa
-- title:
--   P2 M Global Theory T point descends to valuation Ring  c346dfe7d22e: P2 M Global Theory T point descends to valuation Ring  c346dfe7d22e
-- statement:
--   The P2 M Global Theory T point descends to valuation Ring  c346dfe7d22e construction uses the P2 M Global Theory T point descends to valuation Ring  c346dfe7d22e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PointDescendsToValuationRingStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PointDescendsToValuationRingStatement.lean#L13-L14

import Mathlib
import Definitions.hex_d4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PointDescendsToValuationRing
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_02.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UnitThetaConstantsGenerateIntegralTorsionImports
import Definitions.hex_55.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PointDescendsToValuationRingStatement
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_point_descends_to_valuationRing__c346dfe7d22e : ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (W C : Type) [CommRing W] [IsLocalRing W] [Field C] (α : V →+* W) (β : W →+* C) (ga : FractionRing V →+* C), IsLocalHom α → Function.Injective β → β.comp α = ga.comp (algebraMap V (FractionRing V)) → ∀ (X : Scheme.{0}) (y : Sp W ⟶ X) (x : Sp (FractionRing V) ⟶ X), spMap β ≫ y = spMap ga ≫ x → ∃ h : Sp V ⟶ X, spMap α ≫ h = y ∧ jK V ≫ h = x := by sorry

alias «GlobalTheory».«T».«point_descends_to_valuationRing'» := P2M_GlobalTheory_T_point_descends_to_valuationRing__c346dfe7d22e
