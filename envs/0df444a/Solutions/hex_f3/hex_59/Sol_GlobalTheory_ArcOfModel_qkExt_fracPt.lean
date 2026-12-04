-- Prove2me | solution 1 for GlobalTheory.ArcOfModel.qkExt_fracPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:44:31.973327+00:00
-- url     : https://prove2.me/submissions/2e5c9697-2db6-49e4-8ba0-f201f617a40b

import Mathlib
import Definitions.hex_03.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_AnalyticTorusPointBaseEqHolUnifEx
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomTransport
import Definitions.hex_8e.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIntegralDegenerationValues
import Definitions.hex_96.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusTorsionPointsCorrespondValues
import Definitions.hex_1d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FamiliesValuesCorrespond
import Definitions.hex_8c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionPairingValuesOfFamiliesValues
import Definitions.hex_1c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtExtOfTorsion
import Definitions.hex_b4.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNumOf
import Definitions.hex_5c.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsArcLiftExtensionLargerClosedField
import Definitions.hex_c7.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsArcInTraceArc
import Theorems.hex_5f.hex_ca.Thm_GlobalTheory_ArcOfModel_qkExt_of_fracPt
import Theorems.hex_83.hex_1b.Thm_GlobalTheory_AmpleSpan_IsRatio_unique
import Theorems.hex_92.hex_fc.Thm_GlobalTheory_AnPairing_tauBimult
import Theorems.hex_c0.hex_fa.Thm_GlobalTheory_GtDict_IsFamFn_unique
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_95.hex_82.Thm_GlobalTheory_IsRatioFamily_unique
import Theorems.hex_37.hex_6f.Thm_GlobalTheory_SegreCoord_Loc_unique
import Theorems.hex_cc.hex_aa.Thm_GlobalTheory_TorusExt_existsUnique_qkExt
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcOfModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open TorusExt ArcExt
open scoped CategoryTheory.Obj
variable [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
variable {O : Type} [CommRing O] [StarRing O] {D₀ : DegPre ℂ} [Module O D₀.X] {oa : D₀.OAct O} (d : GtDict D₀ oa)
namespace GlobalTheory.ArcOfModel
theorem _root_.solution (k : ℕ) [NeZero k] (a : d.A.La) : QkExt (algebraMap _ ℂ) (fracPt d k a) (d.qk k a) := by
  have hB := AnPairing.tauBimult d
  obtain ⟨q, hq, -⟩ := existsUnique_qkExt hB (algebraMap (FractionRing ℂ) ℂ) (RingHom.comp_id _) (fracPt d k a)
  have h₁ := qkExt_of_fracPt d k a hq
  rw [← IsScalarTower.algebraMap_eq] at h₁
  have e : spMap (algebraMap ℂ ℂ) = 𝟙 _ := Spec.map_id _
  have h₂ : QkExt (algebraMap ℂ ℂ) (d.qk k a) (d.qk k a) :=
    ⟨rfl, by rw [e, Category.id_comp], fun χ => corr_of_val D₀.P.isLB fun y J hJ => by
      rw [val_pull hJ, e, Category.id_comp]; rfl⟩
  rwa [(existsUnique_qkExt hB (algebraMap ℂ ℂ) (RingHom.id_comp _) _).unique h₂ h₁]
end GlobalTheory.ArcOfModel
