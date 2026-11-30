-- Prove2me | solution 1 for GlobalTheory.FrameFinite.exists_det_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:44:30.475935+00:00
-- url     : https://prove2.me/submissions/3ab84493-0b0b-4d54-a029-54fed79beafc

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_d7.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsStableBasOfPullback
import Definitions.hex_ab.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LocallyQuasiFiniteOfTrivialOnFibres
import Definitions.hex_9e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsFiniteOfAmpleDeterminantFramesPullback
import Theorems.hex_e3.hex_a6.Thm_GlobalTheory_FrameBasis_lin_iff
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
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
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.FrameFinite
open GlobalTheory.SecAff GlobalTheory.LN GlobalTheory.ThetaAct GlobalTheory.GeomPointSections GlobalTheory.FrameBasis
variable {Z Y C : Scheme.{0}} {f : Z ⟶ Y} {G : Over Z} {G' : Over Y} {g : G.left ⟶ G'.left}
  [GrpObj G] [GrpObj G'] {L : LB G.left} {L' : LB G'.left} {w : LB.Iso L (L'.pull g)} {N : ℕ}
namespace GlobalTheory.FrameFinite
theorem _root_.solution (hL : L.IsLB) (A : AmpFrames G L N) (i j : A.A.ι) :
    ∃ c m : Γ((A.A.U i ⊓ A.A.U j).toScheme, ⊤)ˣ,
      Det (fun _ : Fin 1 => SecM.ofSec G (A.th i)) (fun _ : Fin 1 => SecM.ofSec G (A.th j))
        (Over.homMk (Z.homOfLE inf_le_left) (by simp) : Over.mk (A.A.U i ⊓ A.A.U j).ι ⟶ Over.mk (A.A.U i).ι)
        (Over.homMk (Z.homOfLE inf_le_right) (by simp) : Over.mk (A.A.U i ⊓ A.A.U j).ι ⟶ Over.mk (A.A.U j).ι) c.val ∧
      Det (fun k => SecM.ofSec G (A.b i k)) (fun k => SecM.ofSec G (A.b j k))
        (Over.homMk (Z.homOfLE inf_le_left) (by simp) : Over.mk (A.A.U i ⊓ A.A.U j).ι ⟶ Over.mk (A.A.U i).ι)
        (Over.homMk (Z.homOfLE inf_le_right) (by simp) : Over.mk (A.A.U i ⊓ A.A.U j).ι ⟶ Over.mk (A.A.U j).ι) m.val ∧
      pa (A.A.U i ⊓ A.A.U j).ι (top_le le_rfl) (A.A.g i j).val = (c ^ A.r * m ^ A.s).val := by
  obtain ⟨c, M, ⟨t, h₁, h₂⟩, h₃, h₄⟩ := A.trans i j
  refine ⟨c, Matrix.GeneralLinearGroup.det M, ⟨Matrix.of fun _ _ => c.val, fun k => ?_, Matrix.det_fin_one _⟩,
    ⟨M.val, fun k => ?_, rfl⟩, ?_⟩
  · rw [lin_iff hL] at h₁ h₂
    rw [Fin.sum_univ_one, one_smul] at h₁
    exact h₁.symm.trans h₂
  · obtain ⟨t, h₁, h₂⟩ := h₃ k
    rw [lin_iff hL] at h₁ h₂
    rw [Fin.sum_univ_one, one_smul] at h₁
    exact h₁.symm.trans h₂
  · refine Eq.trans ?_ h₄
    have e : (A.A.U i ⊓ A.A.U j).topIso.inv = (A.A.U i ⊓ A.A.U j).ι.appLE (A.A.U i ⊓ A.A.U j) ⊤ (top_le le_rfl) :=
      (Scheme.Opens.ι_appLE (A.A.U i ⊓ A.A.U j) (A.A.U i ⊓ A.A.U j) ⊤ (top_le le_rfl)).symm
    rw [e]; rfl
end GlobalTheory.FrameFinite
