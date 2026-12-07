-- Prove2me | solution 1 for GlobalTheory.ThetaRR.IsTate.isometric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T19:28:11.189215+00:00
-- url     : https://prove2.me/submissions/a2c9c63a-7f87-4cba-a24d-2c97c81fee38

import Mathlib
import Definitions.hex_94.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThetaOfPolAV
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_17.hex_19.Thm_GlobalTheory_ArInt_Model_IsConst_pow
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_c2.hex_4a.Thm_GlobalTheory_HermLB_Isometric_pow
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_MulSplit_IsG_pow
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_11.hex_75.Thm_GlobalTheory_PairingLevels_Rep_pow
import Theorems.hex_2e.hex_28.Thm_GlobalTheory_ProjVar_Var_HasVal_pow
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_db.hex_a6.Thm_P2M_GlobalTheory_Weight_pull___11e08d8efad4
import Theorems.hex_35.hex_3d.Thm_P2M_GlobalTheory_Weight_zpow___49dc4175e59e
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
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
open CategoryTheory AlgebraicGeometry Set
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.ArInt
open GlobalTheory GlobalTheory.ThetaRR
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k}
namespace GlobalTheory.ThetaRR
namespace IsTate
theorem _root_.solution {f : X ⟶ X} {hf : f ≫ p = p} {L : HermLB p}
    {w : LB.Iso (L.pull f hf).B (L.pow 4).B} (hw : w.IsGen) {u : ∀ σ : k →+* ℂ, CxPts p σ → ℝ}
    (h : IsTate f hf L w u) (hu : ∀ σ y, CInfAt (u σ) y)
    (hc : ∀ σ σ', (Weight.ofFun (u σ)).IsConj (Weight.ofFun (u σ'))) :
    ((L.raise u hu hc).pull f hf).Isometric ((L.raise u hu hc).pow 4) := by
  refine ⟨w, hw, fun σ a b y ha hb => ?_⟩
  have e := h σ a b y ha hb
  have e₁ : (((L.raise u hu hc).pow 4).φ σ).φ a y = ((L.pow 4).φ σ).φ a y + 4 * u σ y := by
    refine (((L.raise u hu hc).φ σ).zpow_φ _ a y).trans ?_
    refine Eq.trans ?_ (congrArg (· + 4 * u σ y) ((L.φ σ).zpow_φ _ a y).symm)
    change _ * (_ + _) = _
    push_cast
    ring
  have e₂ : (((L.raise u hu hc).pull f hf).φ σ).φ b y =
      ((L.pull f hf).φ σ).φ b y + u σ (PtsOver.map f hf _ y) :=
    (((L.raise u hu hc).φ σ).pull_φ f hf b y).trans
      (congrArg (· + u σ (PtsOver.map f hf _ y)) ((L.φ σ).pull_φ f hf b y).symm)
  rw [e₁, e₂]
  exact e
end IsTate
end GlobalTheory.ThetaRR
