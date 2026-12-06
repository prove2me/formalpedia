-- Prove2me | solution 1 for GlobalTheory.TautFlag.exists_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:19:49.557414+00:00
-- url     : https://prove2.me/submissions/24f3545e-416b-49e9-856e-8205ec616799

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_09.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalInnerProductLift
import Definitions.hex_34.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedImmersionSurjectiveLine
import Definitions.hex_d2.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedFirstIsometricDualO1Statement
import Definitions.hex_26.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedSecondIsometricO1Statement
import Definitions.hex_e8.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianMatrixGreenValueStatement
import Definitions.hex_fc.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcMeasUniv
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_2c.hex_cd.Thm_GlobalTheory_AmpleLocal_Sc_ratio
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_83.hex_e3.Thm_GlobalTheory_FlagZ_Plane_exists_chart_of_bijective
import Theorems.hex_44.hex_3d.Thm_GlobalTheory_IsSymplecticBasis_bijective
import Theorems.hex_08.hex_25.Thm_GlobalTheory_ProjSpace_isAffineOpen_chart
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.ProjSpace GlobalTheory.HermFrame GlobalTheory.ArInt
open GlobalTheory GlobalTheory.TautFlag
namespace GlobalTheory.TautFlag
theorem _root_.solution (σ : ℤ →+* ℂ) (j : Fin 2) : ∃ c : AlgChart (PSpace.str ℤ 1) σ 1,
    c.e.source = ptsIn _ σ (chart ℤ 1 j) ∧ c.e.target = Set.univ ∧
      ∀ y ∈ c.e.source, c.e y 0 = ev _ σ (chart ℤ 1 j) (ratio ℤ 1 j (j.succAbove 0)) y := by
  let e : MvPolynomial (Fin 1) ℤ ≃ₐ[ℤ] Γ(PSpace ℤ 1, chart ℤ 1 j) :=
    (MvPolynomial.renameEquiv ℤ (finSuccAboveEquiv j)).trans (chartAlgEquiv ℤ 1 j)
  have he : MvPolynomial.eval₂Hom (ReciprocityTheory.ChartRestriction.G.DVR.FlatBC.algX (PSpace.str ℤ 1) (chart ℤ 1 j))
      (fun a => ratio ℤ 1 j (j.succAbove a)) = (e : MvPolynomial (Fin 1) ℤ →+* _) :=
    MvPolynomial.ringHom_ext (fun a => (MvPolynomial.eval₂Hom_C _ _ a).trans (e.commutes a).symm)
      fun b => (MvPolynomial.eval₂Hom_X' _ _ b).trans
        ((congrArg (chartAlgEquiv ℤ 1 j) (MvPolynomial.rename_X _ b)).trans
          (chartAlgEquiv_X ℤ 1 j (finSuccAboveEquiv j b))).symm
  obtain ⟨c, hs, ht, hx⟩ := FlagZ.Plane.exists_chart_of_bijective ℤ _ (PSpace.str ℤ 1) σ 1 _
    (isAffineOpen_chart ℤ 1 j) (fun a => ratio ℤ 1 j (j.succAbove a)) (by rw [he]; exact e.bijective)
  exact ⟨c, hs, ht, fun y hy => hx y hy 0⟩
end GlobalTheory.TautFlag
