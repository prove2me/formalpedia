-- Prove2me | Theorems.hex_04.hex_bb.Thm_GlobalTheory_AV_AbVar_exists_factor_abelianSubvariety
-- name    : GlobalTheory.AV.AbVar.exists_factor_abelianSubvariety
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:27:39.595436+00:00
-- url     : https://prove2.me/theorems/04bbc1ff-c0ec-5932-8e8d-fceddaff74aa
-- title:
--   Ab Var: exists factor abelian Subvariety
-- statement:
--   The Ab Var construction uses the exists factor abelian Subvariety property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFactorisationThroughAbelianSubvariety.lean#L15-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFactorisationThroughAbelianSubvariety.lean#L15-L42

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_75.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpObjSmoothOfGeometricallyReduced
import Definitions.hex_f5.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeometricallyIntegralImageOfHomStatement
import Definitions.hex_76.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSubgroupSchemeOfGeometricallyIntegralImageStatement
import Definitions.hex_9f.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeFieldSmoothOfRelativeDimensionExistStatement
import Definitions.hex_b9.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorisationThroughAbelianSubvariety
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar

theorem GlobalTheory.AV.AbVar.exists_factor_abelianSubvariety : ∀ (K : Type) [Field K] (A B : AbVar K) (f : A ⟶ B),
    ∃ (C : AbVar K) (p : A ⟶ C) (i : C ⟶ B), Surjective p.hom.left ∧ IsClosedImmersion i.hom.left ∧ p ≫ i = f := by sorry
