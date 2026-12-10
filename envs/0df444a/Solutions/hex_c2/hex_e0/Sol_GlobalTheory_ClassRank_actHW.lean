-- Prove2me | solution 1 for GlobalTheory.ClassRank.actHW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T06:07:42.373486+00:00
-- url     : https://prove2.me/submissions/da598bb1-db44-45f3-af9c-bb7b79b5168c

import Mathlib
import Definitions.hex_bf.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FrobOrderSpec
import Definitions.hex_91.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvalRepsSurjective
import Definitions.hex_c0.hex_ee.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_DuCount
import Definitions.hex_97.hex_f1.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_DeterminantTwistRowActionMem
import Definitions.hex_3a.hex_fc.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsRec
import Definitions.hex_ac.hex_2b.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_SelfDualAtColLevel
import Definitions.hex_6e.hex_e9.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_GramTotallyDefinite
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_78.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Cartan
import Definitions.hex_24.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevB
import Definitions.hex_52.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_WeylDimShift
import Definitions.hex_27.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_TestSideCounting
import Definitions.hex_2a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharZeroOfSetting
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_e5.hex_0d.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_smul
import Theorems.hex_46.hex_b0.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_smul
import Theorems.hex_e7.hex_ed.Thm_Formalism_L2_G_Cmp_equivSys_HtupW
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.L2.G.Model
noncomputable section
open GlobalTheory GlobalTheory.ClassRank
variable {p : ℕ}
namespace GlobalTheory.ClassRank
theorem _root_.solution (G : GAtP p) (c : G.comp) : (G.lev c).ActHW := by
  have h1 : ∀ (γ : (G.lev c).Γ) (L : G.P.Tup), G.P.IsLatTup L → ∀ x ∈ G.P.HtupW L,
      (G.lev c).actX γ x ∈ G.P.HtupW ((G.lev c).smul γ L) := by
    intro γ L hL x hx
    have h := Submodule.smul_mem _ (((G.lev c).χ γ)⁻¹ : G.Oˣ).1 (Formalism.L2.G.Cmp.equivSys_HtupW G c γ L hL x hx)
    rwa [smul_smul, Units.inv_mul, one_smul] at h
  intro γ L hL
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact h1 γ L hL x hx
  · intro y hy
    have h := h1 γ⁻¹ _ (isLatTup_smul _ γ hL) y hy
    rw [← smul_mul, inv_mul_cancel, smul_one] at h
    refine ⟨_, h, ?_⟩
    show (G.lev c).actX γ ((G.lev c).actX γ⁻¹ y) = y
    rw [← actX_mul, mul_inv_cancel, actX_one]
end GlobalTheory.ClassRank
