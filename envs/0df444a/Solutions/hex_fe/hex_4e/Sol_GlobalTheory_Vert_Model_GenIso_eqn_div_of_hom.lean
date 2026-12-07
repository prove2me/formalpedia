-- Prove2me | solution 1 for GlobalTheory.Vert.Model.GenIso.eqn_div_of_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:45:39.901941+00:00
-- url     : https://prove2.me/submissions/c92ddb87-9ab8-43e2-90a6-3b83812e59e0

import Mathlib
import Definitions.hex_64.hex_f0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsEffAddNsmulDiv
import Definitions.hex_ba.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsVBAndClsDetOfShortExact
import Definitions.hex_11.hex_59.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineHomFromSpecResidueField
import Definitions.hex_4a.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoGenResMapSmulHom
import Theorems.hex_91.hex_31.Thm_GlobalTheory_Vert_Model_genEquiv_resG
import Theorems.hex_e9.hex_62.Thm_GlobalTheory_Vert_Model_GenIso_genEquiv_eqn_div
import Theorems.hex_08.hex_2c.Thm_GlobalTheory_AbLaw_Segre_val_res
import Theorems.hex_7a.hex_81.Thm_GlobalTheory_Cartier_ext_germK
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_6f.hex_9a.Thm_GlobalTheory_Cartier_val_res
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_0f.hex_63.Thm_GlobalTheory_QCoh_pullbackSections_res
import Theorems.hex_25.hex_79.Thm_GlobalTheory_QCoh_pullback_map_app_pullbackSections
import Theorems.hex_0a.hex_bf.Thm_GlobalTheory_QCoh_res_pullbackSections
import Theorems.hex_d4.hex_cd.Thm_GlobalTheory_SheafLES_map_apply
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_84.hex_85.Thm_GlobalTheory_VB_IsFrame_pullback_basis_repr
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_97.hex_c0.Thm_GlobalTheory_VB_IsVB_isQuasicoherent
import Theorems.hex_6b.hex_19.Thm_GlobalTheory_VB_Sub_isQuasicoherent
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory.LB (resG_resG resG_self val_res toMod coord ofSec)
open GlobalTheory.Cartier (IsRegularFn IsRegularSec SecMaps germ_resG ext_germK)
open GlobalTheory.VB (IsVB IsFrame IsSubbundle Chart det)
open GlobalTheory.Twist (resM resM_resM resM_smul app_resM)
open GlobalTheory GlobalTheory.Vert
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
open GlobalTheory.Vert.Model
variable (Z : Model O)
variable {Z} {Z₁ : Model O} {E E' E'' : Z.X.Modules} {r : ℕ}
open GlobalTheory.Vert.Model.GenIso
variable (φ : Z.GenIso E E')
variable (hE : IsVB E r) (hE' : IsVB E' r) (hE'' : IsVB E'' r)
variable {φ} {ψ : E' ⟶ E}
namespace GlobalTheory.Vert.Model.GenIso
theorem _root_.solution (hψ : φ.inv = Z.genRes.map ψ) (c : Chart E r) (c' : Chart E' r)
    {W V : Z.X.Opens} (h : W ≤ Z.gen ⊓ V) (hV : V ≤ c.U ⊓ c'.U) :
    (φ.div hE hE').eqn (c, c') (h.trans (inf_le_inf_left _ hV)) =
      resG Z.X (h.trans inf_le_right) ((c.isFrame.basis (hV.trans inf_le_left)).det
        fun i => ψ.app V (resM E' (hV.trans inf_le_right) (c'.e i))) := by
  have := hE.isQuasicoherent
  have := hE'.isQuasicoherent
  refine (genEquiv (h.trans inf_le_left)).injective ?_
  rw [genEquiv_eqn_div, genEquiv_resG, detUnit, IsFrame.val_detUnit, Module.Basis.det_apply,
    Module.Basis.det_apply, RingHom.map_det]
  refine congrArg _ (Matrix.ext fun i j => ?_)
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Module.Basis.toMatrix_apply,
    Module.Basis.toMatrix_apply, ← c.isFrame.pullback_basis_repr, hψ,
    pullback_map_app_pullbackSections, app_resM]
  congr 2
  exact (res_pullbackSections _ _ _ _ _).trans (pullbackSections_res _ _ _ _ _).symm
end GlobalTheory.Vert.Model.GenIso
