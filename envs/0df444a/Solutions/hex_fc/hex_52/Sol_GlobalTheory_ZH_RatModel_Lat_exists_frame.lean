-- Prove2me | solution 1 for GlobalTheory.ZH.RatModel.Lat.exists_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:41:25.682264+00:00
-- url     : https://prove2.me/submissions/e898ac8a-d410-4ea0-b275-a641e67e7bd8

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_78.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsHomOpenPart
import Definitions.hex_ca.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ImmByOfSpans
import Definitions.hex_11.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjBundleClosureStatement
import Definitions.hex_1c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsInvertibleMatrixChangeOfSpanEq
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_4e.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsHomSpecOfLeRingOnStatement
import Definitions.hex_eb.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFunctionFieldOfIsDominantStatement
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DivIffMemNonzeroLocusStatement
import Definitions.hex_ff.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClosedImmersionBaseChangeProjChartStatement
import Definitions.hex_d1.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsLBGenTrivOfRatiosStatement
import Definitions.hex_36.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericTrivialisationSectionAndPullbackStatement
import Definitions.hex_a2.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsClosedImmersionOfCoordinateDivisibilityStatement
import Definitions.hex_b3.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsPullbackOfProjChartStatement
import Definitions.hex_89.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomogeneousCoordinatesMulVecOfGenericValueStatement
import Definitions.hex_48.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyAbelianSchemeProjectiveClosure
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_21.hex_aa.Thm_GlobalTheory_ZH_RatModel_exists_matrix_map_valF
import Theorems.hex_c3.hex_d8.Thm_GlobalTheory_ZH_mul_inv_apply_mem_of_span_le
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH
open GlobalTheory.Points
open GlobalTheory.ZH.RatModel
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω}
  {Ω' : Type} [Field Ω'] [Algebra o Ω'] {φ : Ω →ₐ[o] Ω'}
namespace GlobalTheory.ZH.RatModel
namespace Lat
theorem _root_.solution {J : Type} [Fintype J] (EE : M.Lat J) (hm : ∀ z i, Pi.single i (1 : Ω) ∈ EE.E z)
    (z : M.Z) : ∃ l : EE.Frame, z ∈ l.W := by
  obtain ⟨U, b, hz, hb, h⟩ := EE.loc z
  obtain ⟨W, hW, hzW, hle⟩ := exists_isAffineOpen_mem_and_subset hz
  have hu : IsUnit b.det := hb.isUnit
  obtain ⟨c, hc⟩ := M.exists_matrix_map_valF (U := W) ⟨z, hzW⟩ b⁻¹ fun w hw i j => by
    have := mul_inv_apply_mem_of_span_le (M.O w) (b := 1) (B := b) (c := b⁻¹) (Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      rw [← h w (hle hw)]
      have e : (1 : Matrix J J Ω) i = Pi.single i 1 := by
        ext j
        simp [Matrix.one_apply, Pi.single_apply, eq_comm]
      rw [e]
      exact hm w i)) (Matrix.mul_nonsing_inv b hu) i j
    rwa [Matrix.one_mul] at this
  refine ⟨⟨W, hW, ⟨z, hzW⟩, b, fun w hw => h w (hle hw), c, ?_⟩, hzW⟩
  rw [← Matrix.nonsing_inv_mul b hu, ← hc]
  congr 1
  ext i j
  exact (M.res_apply W ⟨z, hzW⟩ (c i j)).symm
end Lat
end GlobalTheory.ZH.RatModel
