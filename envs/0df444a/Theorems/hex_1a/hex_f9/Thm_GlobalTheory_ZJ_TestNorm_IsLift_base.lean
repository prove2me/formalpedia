-- Prove2me | Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base
-- name    : GlobalTheory.ZJ.TestNorm.IsLift.base
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:50:59.885418+00:00
-- url     : https://prove2.me/theorems/1af9eb3c-b449-5c2f-bd90-f7d3c1fd264d
-- title:
--   Is Lift: base
-- statement:
--   The Is Lift construction uses the base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsIsRigNorm.lean#L225-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsIsRigNorm.lean#L225-L226

import Mathlib
import Definitions.hex_ac.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_CubicalExtendsSt
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_72.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsInverseExtensionProperClosure
import Definitions.hex_2f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyThetaExtensionTest
import Definitions.hex_69.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UnEqOfFineCharts
import Definitions.hex_c6.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsRigNorm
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
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.TestNorm
open CubeGen
variable {p : ℕ} [Fact p.Prime]
variable {C : Core} {T : C.Theta} {y : Sp (OO p) ⟶ C.Z} (τ : C.Test y)
variable {τ} {c c' : Sp (OO p) ⟶ τ.H.left} {q q' : Sp (PadicAlgCl p) ⟶ pullback τ.H.hom (Out.jK τ.V)}

theorem GlobalTheory.ZJ.TestNorm.IsLift.base (h : IsLift τ c q) : (q ≫ τ.φ) ≫ C.A.hom ≫ C.U.ι = gPt p ≫ y := by sorry
