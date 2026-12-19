-- Prove2me | solution 1 for GlobalTheory.BCT.TrKer.range_Phi_le_forms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T17:36:28.889304+00:00
-- url     : https://prove2.me/submissions/33a55c62-dcba-4059-8f8b-253c5087ae83

import Mathlib
import Definitions.hex_98.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSplitFinMulSplitInf
import Definitions.hex_f0.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAutFormUCoef
import Definitions.hex_51.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenProductOfLocalLevelsUnitary
import Definitions.hex_e5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightEqOfFinitePartNeBot
import Definitions.hex_d7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousMatrixCoeffInfinitePlacesWeightRepStatement
import Definitions.hex_63.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteUnitaryRationalPointSplitFiniteInfiniteStatement
import Definitions.hex_0f.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanRealPointsWeightRepresentationEqTopStatement
import Definitions.hex_81.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedVectorFormValuesMemISupFixedPartsStatement
import Definitions.hex_76.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorFormTensorRangeLeUnitaryAutFormsWeightLeve
import Theorems.hex_26.hex_4f.Thm_GlobalTheory_BCT_TrKer_RangeLe_phiFun_mem_forms
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_10.hex_ec.Thm_Formalism_L2_Th1_E_AnaSys_Rd_id
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id
import Theorems.hex_84.hex_21.Thm_Formalism_MainNotions_ColumnSystems_Pf_map_span
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_32.hex_17.Thm_GlobalTheory_BCT_TrKer_Phi_tmul
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_8e.hex_7d.Thm_GlobalTheory_Toroidal_IsToricChart_forms
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_73.hex_2a.Thm_PI_ScRefExists_LG_Phi_tmul
import Theorems.hex_c8.hex_7d.Thm_PI_UnitaryGroupMassFormula_UJClassMass_Phi_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.BCT.TrKer.Phi_tmul



set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.BCT.TrKer
open scoped Classical TensorProduct Topology
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.TrKer
open GlobalTheory.BCT.TrKer.RangeLe
namespace GlobalTheory.BCT.TrKer
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ n : ℕ, 1 ≤ n → ∀ (S : Set (Pl E)), IsSection S → ∀ (lam : InfinitePlace E → DomWeight n) (K' : ∀ w : Pl E, Subgroup (UL n w)), IsLevelFam (fun w : Pl E => MonoidHom.id (UL n w)) (KL n) K' → LinearMap.range (Phi S lam K') ≤ forms S lam K' := by
  intro E _ _ _ hU n _ S _ lam K' hK
  rw [LinearMap.range_eq_map, ← TensorProduct.span_tmul_eq_top, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨F, w, rfl⟩, rfl⟩
  rw [Phi_tmul]
  exact phiFun_mem_forms hU S lam K' hK F.1 F.2 w
end GlobalTheory.BCT.TrKer
