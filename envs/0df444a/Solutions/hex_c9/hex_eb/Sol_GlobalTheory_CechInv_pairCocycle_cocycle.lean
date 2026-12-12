-- Prove2me | solution 1 for GlobalTheory.CechInv.pairCocycle_cocycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:14:51.853412+00:00
-- url     : https://prove2.me/submissions/3e5139b4-38a8-4a1b-9f47-a32d0cd991bd

import Mathlib
import Definitions.hex_75.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMapCompDualMap
import Definitions.hex_91.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineOpenInfOfIsSeparated
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_c5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivativeCechCocycleInvariantVectorFieldIsCobou
import Theorems.hex_3a.hex_6f.Thm_GlobalTheory_CechInv_ext_of_valR
import Theorems.hex_3a.hex_b3.Thm_GlobalTheory_CechInv_cocycle_at
import Theorems.hex_29.hex_ec.Thm_GlobalTheory_CechInv_valR_pairCocycle
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_09.hex_92.Thm_GlobalTheory_FormalCocycle_cocycle_at
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_5e.hex_74.Thm_GlobalTheory_HolHom_valR_res
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_36.hex_e0.Thm_GlobalTheory_Points_ext_of_valR
import Theorems.hex_88.hex_21.Thm_GlobalTheory_Points_valR_add
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_67.hex_65.Thm_GlobalTheory_SecAff_cocycle_at
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_97.hex_fb.Thm_GlobalTheory_ZH_CrdCalc_valR_res
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechKS
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CechInv
variable {K : Type} [Field K] {A : Over (Sp K)} {J : Type}
variable [GrpObj A]
namespace GlobalTheory.CechInv
theorem _root_.solution (V : J → A.left.Opens) (φ : ∀ a b, Γ(A.left, V a ⊓ V b))
    (hφ : ∀ (a b c : J) (P : GPt A), P.In (V a) → P.In (V b) → P.In (V c) →
      valR P.x _ (φ a b) + valR P.x _ (φ b c) = valR P.x _ (φ a c)) (a b d : J × J × J) :
    ((A ⊗ A).left.presheaf.map (homOfLE (inf_le_left : pairOpen V a ⊓ pairOpen V b ⊓ pairOpen V d ≤ pairOpen V a ⊓ pairOpen V b)).op).hom (pairCocycle V φ a b) + ((A ⊗ A).left.presheaf.map (homOfLE (le_inf (inf_le_left.trans inf_le_right) inf_le_right : pairOpen V a ⊓ pairOpen V b ⊓ pairOpen V d ≤ pairOpen V b ⊓ pairOpen V d)).op).hom (pairCocycle V φ b d) = ((A ⊗ A).left.presheaf.map (homOfLE (le_inf (inf_le_left.trans inf_le_left) inf_le_right : pairOpen V a ⊓ pairOpen V b ⊓ pairOpen V d ≤ pairOpen V a ⊓ pairOpen V d)).op).hom (pairCocycle V φ a d) := by
  refine ext_of_valR _ _ _ fun C _ z hz ↦ ?_
  have ha : ⊤ ≤ z ⁻¹ᵁ pairOpen V a := fun _ h ↦ (hz h).1.1
  have hb : ⊤ ≤ z ⁻¹ᵁ pairOpen V b := fun _ h ↦ (hz h).1.2
  have hd : ⊤ ≤ z ⁻¹ᵁ pairOpen V d := fun _ h ↦ (hz h).2
  rw [GlobalTheory.Points.valR_add _ _ hz, GlobalTheory.Points.valR_res _ _ hz, GlobalTheory.Points.valR_res _ _ hz,
    GlobalTheory.Points.valR_res _ _ hz, valR_pairCocycle V φ a b z (fun _ h ↦ ⟨ha h, hb h⟩),
    valR_pairCocycle V φ b d z (fun _ h ↦ ⟨hb h, hd h⟩), valR_pairCocycle V φ a d z (fun _ h ↦ ⟨ha h, hd h⟩)]
  have e1 := cocycle_at hφ (z ≫ μ[A].left) (a := a.1) (b := b.1) (c := d.1)
    (fun _ h ↦ (ha h).1.1) (fun _ h ↦ (hb h).1.1) (fun _ h ↦ (hd h).1.1)
  have e2 := cocycle_at hφ (z ≫ (fst A A).left) (a := a.2.1) (b := b.2.1) (c := d.2.1)
    (fun _ h ↦ (ha h).1.2) (fun _ h ↦ (hb h).1.2) (fun _ h ↦ (hd h).1.2)
  have e3 := cocycle_at hφ (z ≫ (snd A A).left) (a := a.2.2) (b := b.2.2) (c := d.2.2)
    (fun _ h ↦ (ha h).2) (fun _ h ↦ (hb h).2) (fun _ h ↦ (hd h).2)
  linear_combination e1 - e2 - e3
end GlobalTheory.CechInv
