-- Prove2me | Theorems.hex_2c.hex_4d.Thm_GlobalTheory_QkNumberField_IsTower_exists_isPullQk
-- name    : GlobalTheory.QkNumberField.IsTower.exists_isPullQk
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:39:30.250112+00:00
-- url     : https://prove2.me/theorems/2c4d11fa-b056-5ee9-bc34-f80f14ea20c8
-- title:
--   Is Tower: exists is Pull Qk
-- statement:
--   The Is Tower construction uses the exists is Pull Qk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsNumberFieldQkPointsComplexDegeneration.lean#L266-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsNumberFieldQkPointsComplexDegeneration.lean#L266-L297

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_6d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsPullQk
import Definitions.hex_1c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtExtOfTorsion
import Definitions.hex_a3.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiEvenTauBimultDescendOfInjective
import Definitions.hex_7b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullDegCancelTowerOfFields
import Definitions.hex_a0.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNumberFieldQkPointsComplexDegeneration
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.QkNumberField
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArcPull GlobalTheory.TorusExt GlobalTheory.ArcExt
open GlobalTheory.PsiEvenPull (proj)
open scoped CategoryTheory.Obj
attribute [local instance] gtGroup
variable {K₀ K₁ K : Type} [Field K₀] [Field K₁] [Field K] {α : K₀ →+* K₁} {β : K₁ →+* K} {D₀ : DegPre K₀}
  {D₁ : DegPre K₁} {D : DegPre K}
variable {h₁ : IsPullDeg α D₀ D₁} {h₂ : IsPullDeg β D₁ D} {h : IsPullDeg (β.comp α) D₀ D}

theorem GlobalTheory.QkNumberField.IsTower.exists_isPullQk (C : IsTower h₁ h₂ h) (hG : GlobalFnsSt) (hB : D₀.TauBimult)
    [Algebra (FractionRing K₀) K₁] [Algebra (FractionRing K₀) (FractionRing K)]
    (hα : ∀ r, algebraMap (FractionRing K₀) K₁ (algebraMap K₀ _ r) = α r) (hF : Compat (β.comp α) (FractionRing K))
    (f : K₁ →+* FractionRing K) (hf : f.comp (algebraMap (FractionRing K₀) K₁) = algebraMap (FractionRing K₀) _)
    (e : (algebraMap K (FractionRing K)).comp β = f) {k : ℕ} (z : QkPt D₀ K₁ k) (x : QkPt D (FractionRing K) k)
    (hy : x.y = h.xe.symm z.y) (hx : IsPullGtF (β.comp α) h (FractionRing K) (gtExt D₀ f hf z.g) x.g) :
    ∃ x₂, IsPullQk h₂ x₂ x := by sorry
