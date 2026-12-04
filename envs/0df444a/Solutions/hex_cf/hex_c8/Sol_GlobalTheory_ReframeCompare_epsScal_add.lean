-- Prove2me | solution 1 for GlobalTheory.ReframeCompare.epsScal_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:30:20.771485+00:00
-- url     : https://prove2.me/submissions/85b04c61-16ac-4134-87ad-edaaca3b9b87

import Mathlib
import Definitions.hex_f1.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ReFrameIffReframeIntegral
import Definitions.hex_17.hex_20.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPf
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_a3.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointFieldFromTestRing
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralFrameChangeIntegralInvertibleMatrix
import Definitions.hex_c2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsCombAtGMulVec
import Definitions.hex_99.hex_90.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TanLinOfCombLinear
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_66.hex_7b.Thm_GlobalTheory_FrameTangent_smT_left
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_3f.hex_b3.Thm_GlobalTheory_TanMod_smT_left
import Theorems.hex_e8.hex_b9.Thm_P2M_GlobalTheory_Frames_NonzeroGenerates_spMap_comp__4a0bc5d1b73d
import Theorems.hex_f7.hex_9e.Thm_P2M_GlobalTheory_Frames_SecCalc_spMap_comp__7a01e427db9f
import Theorems.hex_cd.hex_76.Thm_P2M_GlobalTheory_SecGlue_spMap_comp__8f671bc530ae
import Theorems.hex_0f.hex_ab.Thm_P2M_GlobalTheory_TanMod_spMap_comp__ec2060aa7fa9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ReframeCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.GeneralizedScalarsNumberField
open Formalism.L2.PjFree (FrBaseChg ReFrame XoNumPt TanLin SClause IntRebase)
variable {V R : Type} [CommRing V] [CommRing R] [Algebra V R] {G : Over (Sp V)} [GrpObj G]
namespace GlobalTheory.ReframeCompare
theorem _root_.solution (v : epsOver V R ⟶ G) (h0 : epsScal G 0 v = 1) (a b : R) :
    epsScal G (a + b) v = epsScal G a v * epsScal G b v := by
  obtain ⟨φ, hφ⟩ : ∃ φ : overAt (spMap (algebraMap V R)) (DualNumber R) ⟶ epsOver V R,
      φ.left = 𝟙 (Sp (DualNumber R)) :=
    ⟨Over.homMk (𝟙 (Sp (DualNumber R))) ((Category.id_comp _).trans
      (Formalism.L2.PjFree.spMap_comp' (algebraMap V R) (algebraMap R (DualNumber R))).symm), rfl⟩
  have hl : ∀ u : epsOver V R ⟶ G, (φ ≫ u).left = u.left := fun u => by
    rw [Over.comp_left, hφ]; exact Category.id_comp _
  have hs : ∀ a : R, GlobalTheory.FrameTangent.smT (spMap (algebraMap V R)) a (φ ≫ v) = φ ≫ epsScal G a v :=
    fun a => Over.OverMorphism.ext (by rw [GlobalTheory.FrameTangent.smT_left, hl, hl]; rfl)
  have h := GlobalTheory.FrameTangent.smT_add (spMap (algebraMap V R)) (φ ≫ v)
    (by rw [hs, h0, MonObj.comp_one]) a b
  rw [hs, hs, hs, ← MonObj.comp_mul] at h
  apply Over.OverMorphism.ext
  rw [← hl, h, hl]
end GlobalTheory.ReframeCompare
