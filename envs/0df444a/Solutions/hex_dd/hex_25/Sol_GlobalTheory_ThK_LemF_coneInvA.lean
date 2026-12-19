-- Prove2me | solution 1 for GlobalTheory.ThK.LemF.coneInvA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T14:43:02.70202+00:00
-- url     : https://prove2.me/submissions/3570a7e4-f648-4bc7-801a-b34cb5fba6d7

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeEvFun
import Definitions.hex_de.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalEigenStabilizerStatement
import Definitions.hex_7c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalEigenTriplesStatement
import Definitions.hex_6f.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerHaarTripleStatement
import Definitions.hex_af.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeInvarianceFirstOfHyp
import Theorems.hex_1c.hex_d0.Thm_Formalism_FourierDecayAlt_P_A6x6_inv_mem
import Theorems.hex_d2.hex_bc.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_inv_mem
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_c6.hex_eb.Thm_GlobalTheory_BigCell_e1
import Theorems.hex_6d.hex_a8.Thm_GlobalTheory_BigCell_e2
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_bd.hex_09.Thm_GlobalTheory_LFun_ConjParam_inv_mem
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_Orb_IsGroupCoord_inv_mem
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_0a.hex_b8.Thm_GlobalTheory_T_config_a_local_eigen_stabilizer
import Theorems.hex_d7.hex_81.Thm_GlobalTheory_T_config_a_local_eigen_triples
import Theorems.hex_ed.hex_dd.Thm_GlobalTheory_T_config_a_stabilizer_haar_triple
import Theorems.hex_35.hex_27.Thm_GlobalTheory_ThK_locOp_mem
import Theorems.hex_b7.hex_73.Thm_GlobalTheory_ThK_mem_KAt
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
namespace GlobalTheory.ThK.LemF
theorem _root_.solution (hP : GlobalTheory.FunPr.Hypotheses₂) : ConeInvA := by
  intro F E _ _ _ _ _ σ B b a' G G₁ H H' hcfg e he ei ev hloc K hK X om om' om₁ om₁' hT hT₁ v μK μ hμK hμ l hl g hg φ hφ
  obtain ⟨m, hm, hAe⟩ := GlobalTheory.T.config_a_local_eigen_stabilizer hP F E σ B b a' G G₁ H H' hcfg e he ei ev hloc K hK X om om' om₁ om₁' hT hT₁ v μK μ hμK hμ
  have hφg := locOp_mem v (om (g, 1)) φ
  obtain ⟨hB1, hB2, hB3⟩ := GlobalTheory.T.config_a_local_eigen_triples hP F E σ B b a' G G₁ H H' hcfg e he ei ev hloc X om om' om₁ om₁' hT hT₁ v l hl φ hφ
  have hmem : ∀ (k : KAt K (evFin F v)) (t : idelesAt E (evFin F v)), (m t.1)⁻¹ * k.1 ∈ UAt σ G.V (evFin F v) :=
    fun k t => (UAtSub σ G.V (evFin F v)).mul_mem ((UAtSub σ G.V (evFin F v)).inv_mem (hm t.1 t.2).2) (mem_KAt.1 k.2).2
  rw [(hAe l _ hφg).2, (hAe l φ hφ).2]
  have e1 : ∀ (k : KAt K (evFin F v)) (t : idelesAt E (evFin F v)),
      coneEvFun B G H H' om v (ev v) l (locOp v (om (g, 1)) φ) ((m t.1)⁻¹ * k.1) =
        coneEvFun B G H H' om v (ev v) l φ ((m t.1)⁻¹ * k.1 * g) := fun k t => hB2 g hg _ (hmem k t)
  simp_rw [e1]
  refine GlobalTheory.T.config_a_stabilizer_haar_triple hP F E σ B b a' G G₁ H H' hcfg K hK X om om' om₁ om₁' hT hT₁ v μK μ hμK hμ m hm _ hB1 hB3
    (fun g' hg' => ?_) g hg
  have e2 : ∀ p : KAt K (evFin F v) × idelesAt E (evFin F v),
      coneEvFun B G H H' om v (ev v) l φ ((m p.2.1)⁻¹ * p.1.1 * g') =
        coneEvFun B G H H' om v (ev v) l (locOp v (om (g', 1)) φ) ((m p.2.1)⁻¹ * p.1.1) :=
    fun p => (hB2 g' hg' _ (hmem p.1 p.2)).symm
  simp_rw [e2]
  exact (hAe l _ (locOp_mem v (om (g', 1)) φ)).1
end GlobalTheory.ThK.LemF
