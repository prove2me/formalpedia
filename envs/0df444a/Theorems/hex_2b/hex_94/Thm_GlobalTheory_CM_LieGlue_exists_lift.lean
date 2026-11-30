-- Prove2me | Theorems.hex_2b.hex_94.Thm_GlobalTheory_CM_LieGlue_exists_lift
-- name    : GlobalTheory.CM.LieGlue.exists_lift
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:51:58.140909+00:00
-- url     : https://prove2.me/theorems/2b94a2a0-0d62-536c-96f6-4151f4a3218e
-- title:
--   Lie Glue: exists lift
-- statement:
--   The Lie Glue construction uses the exists lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/LieLatticeLocalBasisDescription.lean#L173-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/LieLatticeLocalBasisDescription.lean#L173-L180

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeComp
import Definitions.hex_9b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SemiAbelianHomExtensionUnique
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_e5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnivChartOfStandardSmooth
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_75.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeLocalBasisDescription
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.LieGlue

theorem GlobalTheory.CM.LieGlue.exists_lift {R R₁ R₂ : Type} [CommRing R] [CommRing R₁] [CommRing R₂] {f : R →+* R₁} {g : R₁ →+* R₂}
    {h : R →+* R₂} (e : g.comp f = h) {G : Over (Sp R)} {G₁ : Over (Sp R₁)} {G₂ : Over (Sp R₂)} [GrpObj G] [GrpObj G₁]
    [GrpObj G₂] {φ : G₁.left ⟶ G.left} {χ : G₂.left ⟶ G.left} (h₁ : IsGrpPullback G₁ G (spMap f) φ)
    (h₂ : IsGrpPullback G₂ G (spMap h) χ) : ∃ ψ, ψ ≫ φ = χ ∧ IsGrpPullback G₂ G₁ (spMap g) ψ := by sorry
