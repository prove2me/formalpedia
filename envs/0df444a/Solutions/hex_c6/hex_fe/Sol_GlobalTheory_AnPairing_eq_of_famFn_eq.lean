-- Prove2me | solution 1 for GlobalTheory.AnPairing.eq_of_famFn_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T10:21:02.384466+00:00
-- url     : https://prove2.me/submissions/9a4539f7-fc29-4f94-bde4-6aff199b696d

import Mathlib
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_82.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ExistsChartComplexPoint
import Definitions.hex_de.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFamOfReps
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_4a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SectionsEquivAnArcTheta
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_90.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPhiEqShift
import Theorems.hex_ee.hex_ab.Thm_GlobalTheory_AnPairing_ptB_fst
import Theorems.hex_d9.hex_e2.Thm_GlobalTheory_AnPairing_ptB_prB
import Theorems.hex_f5.hex_8b.Thm_P2M_GlobalTheory_AnPairing_isLift_fam__37d61b3e6f9d
import Theorems.hex_9e.hex_b1.Thm_GlobalTheory_isReduced_of_smooth_complex
import Theorems.hex_f1.hex_43.Thm_GlobalTheory_jFK_comp_jK_complex
import Theorems.hex_ad.hex_8c.Thm_P2M_GlobalTheory_ComplexPoints_eq_of_valAt__eq_437ab7d0d2f0
import Theorems.hex_2f.hex_d7.Thm_P2M_GlobalTheory_FrameValue_valAt__sec_9a5221679090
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
noncomputable section
open GlobalTheory GlobalTheory.AnPairing
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open FrameValue TwistedTheta
variable {O : Type} [CommRing O] [StarRing O] [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
  {D : DegPre ℂ} [Module O D.X] {oa : D.OAct O} (d : GtDict D oa)
namespace GlobalTheory.AnPairing
theorem _root_.solution {k : ℕ} {s t : Fam D ℂ k} {α : d.A.X} (h : famFn d s α = famFn d t α) (i : Fin 4 → D.P.L.ι) :
    (s.s (d.eX α)).f i = (t.s (d.eX α)).f i := by
  have hT : (TF (R := ℂ) ℂ).hom = 𝟙 (Sp ℂ) := jFK_comp_jK_complex
  have hp : (DegPre.BF D ℂ).hom = pullback.fst (TF (R := ℂ) ℂ).hom D.P.A.hom :=
    (congrArg (pullback.fst (TF (R := ℂ) ℂ).hom D.P.A.hom ≫ ·) hT).trans (Category.comp_id _)
  have := D.P.isAb.smooth
  have : Smooth (DegPre.BF D ℂ).hom := by rw [hp]; infer_instance
  have := isReduced_of_smooth_complex _ (DegPre.BF D ℂ).hom inferInstance
  refine ComplexPoints.eq_of_valAt'_eq (DegPre.BF D ℂ).hom _ _ _ fun x hx hi => ?_
  let x' : 𝟙_ (Over (Sp ℂ)) ⟶ DegPre.BF D ℂ := Over.homMk x hx
  obtain ⟨z, hz⟩ := d.u.ex_onto (x' ≫ DegPre.prB D ℂ)
  have e : ptB d z = x' := by
    apply CartesianMonoidalCategory.hom_ext
    · refine (ptB_fst d z).trans (Over.OverMorphism.ext ?_)
      exact (Over.w (x' ≫ fst _ _)).symm.trans ((congrArg ((x' ≫ fst _ _).left ≫ ·) hT).trans (Category.comp_id _))
    · exact (ptB_prB d z).trans hz
  obtain rfl : (ptB d z).left = x := congrArg (·.left) e
  exact (valAt'_sec D.P.isLB _ (isLift_famφ d α z) hi).trans ((congrArg (· * _) (congrFun h z)).trans
    (valAt'_sec D.P.isLB _ (isLift_famφ d α z) hi).symm)
end GlobalTheory.AnPairing
