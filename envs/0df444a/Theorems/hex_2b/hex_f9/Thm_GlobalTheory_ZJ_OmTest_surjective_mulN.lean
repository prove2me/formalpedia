-- Prove2me | Theorems.hex_2b.hex_f9.Thm_GlobalTheory_ZJ_OmTest_surjective_mulN
-- name    : GlobalTheory.ZJ.OmTest.surjective_mulN
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:51:21.468325+00:00
-- url     : https://prove2.me/theorems/2bf97a12-9f2e-5a46-bab5-5c68fd6e334d
-- title:
--   Om Test: surjective mul N
-- statement:
--   The Om Test construction uses the surjective mul N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/BaseChangeTestOfSurjectiveMulAbelianVariety.lean#L38-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/BaseChangeTestOfSurjectiveMulAbelianVariety.lean#L38-L90

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_3b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSchemeProperClosureDataBasicProperties
import Definitions.hex_9e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsMaximalComapMaximalIdealOO
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingStalkGeneric
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_65.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_BaseChangeTestOfSurjectiveMulAbelianVariety
import Theorems.hex_aa.hex_d4.Thm_GlobalTheory_Diag_surjective_mulN
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.OmTest
open TopologicalSpace

theorem GlobalTheory.ZJ.OmTest.surjective_mulN {S : Scheme.{0}} (G : Over S) [GrpObj G] [IsCommMonObj G] [GeometricallyIntegral G.hom]
    (n : ℕ) (ho : IsOpen (Set.range (ReciprocityTheory.ChartRestriction.G.Semi.mulN G n).left)) :
    Function.Surjective (ReciprocityTheory.ChartRestriction.G.Semi.mulN G n).left := by sorry
