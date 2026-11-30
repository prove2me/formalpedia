-- Prove2me | Theorems.hex_41.hex_f1.Thm_GlobalTheory_ZV_GraphSystem_gs_prodSec
-- name    : GlobalTheory.ZV.GraphSystem.gs_prodSec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:31:29.473121+00:00
-- url     : https://prove2.me/theorems/41f1ad4a-ebcc-5456-8fc2-f2d431a6c21b
-- title:
--   Graph System: gs prod Sec
-- statement:
--   The Graph System construction uses the gs prod Sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/MemSubringOfLocalInverse.lean#L158-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/MemSubringOfLocalInverse.lean#L158-L163

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordBcScaleUnique
import Definitions.hex_69.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSegreCoordinates
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
import Definitions.hex_24.hex_91.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MemSubringOfLocalInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory.ZV
noncomputable section
open GlobalTheory GlobalTheory.ZV GlobalTheory.ZV.GraphSystem
open GlobalTheory.CechPic GlobalTheory.EndOnTorsion GlobalTheory.AmpleSpan
variable {X Y Z : Scheme.{0}}
variable {X₁ X₂ : Scheme.{0}} {M₁ : LB X₁} {M₂ : LB X₂} (a₁ : Y ⟶ X₁) (a₂ : Y ⟶ X₂)

theorem GlobalTheory.ZV.GraphSystem.gs_prodSec (s : M₁.Sec) (t : M₂.Sec) (y : Y) {j : M₁.ι} {k : M₂.ι} (hj : a₁ y ∈ M₁.U j) (hk : a₂ y ∈ M₂.U k) :
    gs (𝟙 Y) y _ ((prodSec a₁ a₂ s t).f (fun _ => j, fun _ => k)) = gs a₁ y _ (s.f j) * gs a₂ y _ (t.f k) := by sorry
