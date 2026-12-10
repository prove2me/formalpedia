-- Prove2me | solution 1 for GlobalTheory.PtExt.isCan_ofForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T10:48:29.884214+00:00
-- url     : https://prove2.me/submissions/339d0704-727d-4486-94f6-8dcb89ac5046

import Mathlib
import Definitions.hex_39.hex_e4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniquePairsToTower_c0fcb6aee1943f7a
import Definitions.hex_23.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormPrimNeZero
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Theorems.hex_b4.hex_b4.Thm_GlobalTheory_PtExt_Dat_coc_ofForm
import Theorems.hex_a3.hex_94.Thm_GlobalTheory_PtExt_Dat_om_ofForm
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_e6.hex_00.Thm_GlobalTheory_ZJ_Core_Test_cl
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PtExt
variable {R : Type} [CommRing R]
variable {A : Over (Sp R)} [GrpObj A] {p : ℕ} {G : PDivGroup p R}
variable {t : G.TorsionTower A} {c : primDR A} (d : Dat t c)
namespace GlobalTheory.PtExt
theorem _root_.solution (t : G.TorsionTower A) (f : Form (A.hom ≫ 𝟙 _)) (hf : Form.cl _ f ∈ primDR A) :
    IsCan t ⟨_, hf⟩ (G.rigOfOmega ⟨fun n ↦ cotVal f.1 (t.y n), cotVal_form_res t f⟩) :=
  ⟨Dat.ofForm t f hf, 0, _, fun n ↦ (Dat.coc_ofForm t f hf n).symm, fun n ↦ (Dat.om_ofForm t f hf n).symm, rfl⟩
end GlobalTheory.PtExt
