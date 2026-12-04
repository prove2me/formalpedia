-- Prove2me | solution 1 for GlobalTheory.ArcOfModel.exists_tateIsoQ_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:42:13.046736+00:00
-- url     : https://prove2.me/submissions/781a7905-641f-4920-a3c9-d6075bd4921d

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
import Theorems.hex_8f.hex_16.Thm_GlobalTheory_ArcOfModel_weilQkIs_qkExt
import Theorems.hex_5f.hex_ca.Thm_GlobalTheory_ArcOfModel_qkExt_of_fracPt
import Theorems.hex_92.hex_fc.Thm_GlobalTheory_AnPairing_tauBimult
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_8b.hex_74.Thm_GlobalTheory_TorusExt_qkExt_congr
import Theorems.hex_24.hex_94.Thm_GlobalTheory_TorusExt_qkExt_iff
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {D₀ : DegPre ℂ}
  [Module (𝓞 E) D₀.X] {oa : letI := H.starRing; D₀.OAct (𝓞 E)} (d : letI := H.starRing; GtDict D₀ oa)
namespace GlobalTheory.ArcOfModel
theorem _root_.solution (hL : Laws) (hL₂ : Laws2) (he : D₀.PsiEven) (I : TateIsoQ D D₀ oa ℂ) (F : Type) [Field F]
    [IsAlgClosed F] [Algebra (FractionRing ℂ) F] : letI := H.starRing
    ∃ I' : TateIsoQ D D₀ oa F,
      (∀ n, (I'.ζ n : F) = algebraMap (FractionRing ℂ) F (algebraMap ℂ _ (I.ζ n : ℂ))) ∧
      ∀ (k : ℕ) [NeZero k] (v : D.La) (a : d.A.La), QkPt.Equiv D₀ ℂ (d.qk k a) (I.ev k v) →
        ∀ q, QkExt (algebraMap _ F) (fracPt d k a) q → QkPt.Equiv D₀ F q (I'.ev k v) := by
  let _ := H.starRing
  have hB := AnPairing.tauBimult d
  have hf : ((algebraMap (FractionRing ℂ) F).comp (algebraMap ℂ _)).comp (algebraMap (FractionRing ℂ) ℂ) =
      algebraMap (FractionRing ℂ) F := by
    rw [RingHom.comp_assoc, algebraMap_comp]; rfl
  refine ⟨tateExt _ hf hB hL I (weilQkIs_qkExt hL hL₂ he hB _ hf), fun _ => rfl, fun k _ v a h q hq => ?_⟩
  rw [(qkExt_iff hB _ hf _ _).1 (qkExt_of_fracPt d k a hq)]
  exact qkExt_congr hB _ hf h
end GlobalTheory.ArcOfModel
