-- Prove2me | solution 1 for UpperTheory.TNZ.Grp.step_Jinv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T10:51:16.886314+00:00
-- url     : https://prove2.me/submissions/91e45dfc-bdd2-40b1-80c6-ff3ed11df265

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_5e.hex_3d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PJinv
import Theorems.hex_3f.hex_f0.Thm_UpperTheory_TNZ_Grp_P_Jinv_inv_mem
import Theorems.hex_1c.hex_d0.Thm_Formalism_FourierDecayAlt_P_A6x6_inv_mem
import Theorems.hex_d2.hex_bc.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_inv_mem
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_de.hex_d6.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_fe
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_cf.hex_52.Thm_Formalism_L2_SG_Pf_LocVolPrim_fe
import Theorems.hex_b3.hex_68.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_RI_Hyp_fe
import Theorems.hex_bc.hex_a9.Thm_Formalism_L2_Th1_A_Plus_map_inv
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_32.hex_9d.Thm_GlobalTheory_FlagBundle_Mat_map_inv
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d9.hex_df.Thm_PI_LevelKSplit_W_SemiG_Dat_fe
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem
import Theorems.hex_44.hex_0c.Thm_PI_ScPiBuildW_Loc_LocFrame_fe
import Theorems.hex_fe.hex_c6.Thm_PI_ScRefExists_ApP_inv_mem
import Theorems.hex_42.hex_48.Thm_PI_VolSemiDirect_W_PG_Dat_fe
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_14.hex_0f.Thm_WlocSk_Grp_inv_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} (G : Grp k n)
open P_Jinv
namespace UpperTheory.TNZ.Grp
theorem _root_.solution : JacquetInverseProp G := by
  intro hU0 hB g hg
  have hU : CcUm G := hU0 G.s G.μ (fun a b => ⟨_, hB.2.2.2 a b⟩)
  obtain ⟨hK, hJ⟩ := hg
  obtain ⟨h, rfl⟩ := hK
  have hinj : Function.Injective (algebraMap 𝒪[k] k) := Subtype.val_injective
  have hmem : (h : Matrix (Fin n) (Fin n) 𝒪[k]) ∈ S G hU := by
    intro a b
    by_cases hab : G.bl b < G.bl a
    · obtain ⟨y, hy, hyx⟩ := hJ a b hab
      have hy' : y = (h : Matrix (Fin n) (Fin n) 𝒪[k]) a b := hinj hyx
      have e1 : fe G a b = cc G.μ (G.bl b) (G.bl a) := if_pos hab
      rw [e1, ← hy']
      exact hy
    · have e1 : fe G a b = 0 := if_neg hab
      rw [e1, pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
  have hi := inv_mem G hU h hmem
  refine ⟨⟨h⁻¹, (map_inv _ h)⟩, fun i j hij => ?_⟩
  refine ⟨((h⁻¹ : GL (Fin n) 𝒪[k]) : Matrix (Fin n) (Fin n) 𝒪[k]) i j, ?_, ?_⟩
  · have := hi i j
    have e1 : fe G i j = cc G.μ (G.bl j) (G.bl i) := if_pos hij
    rwa [e1] at this
  · rw [← map_inv]
    rfl
end UpperTheory.TNZ.Grp
