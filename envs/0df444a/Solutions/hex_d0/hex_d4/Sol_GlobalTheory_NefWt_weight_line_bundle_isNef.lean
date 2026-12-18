-- Prove2me | solution 1 for GlobalTheory.NefWt.weight_line_bundle_isNef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:27:25.126556+00:00
-- url     : https://prove2.me/submissions/dcaf0166-1720-492a-b79e-44236c932ce2

import Definitions.hex_44.hex_9e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_TamagawaNumberSpecialUnitary
import Definitions.hex_b4.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefLineBundleWeightGap
import Definitions.hex_e4.hex_98.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_Hypotheses2
import Definitions.hex_eb.hex_ce.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_IsNefHodgeBundleHeadWeight
import Definitions.hex_81.hex_c9.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_IsNefHodgeBundleTailWeight
import Definitions.hex_2f.hex_1b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_IsNefHodgeBundleUnitWeight
import Definitions.hex_0f.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefLineBundleWeightGapStatement
import Definitions.hex_df.hex_08.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_BaseWeightLineBundleIsNef
import Theorems.hex_d9.hex_8e.Thm_Formalism_CyclotomicNorms_Sqf_decomp
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_0e.hex_c5.Thm_Formalism_HC_Der_decomp
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_39.hex_39.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FrTanAlg_decomp
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_66.hex_e3.Thm_GlobalTheory_HermLB_isNef_triv
import Theorems.hex_ea.hex_dc.Thm_GlobalTheory_IsBig_of_cls_eq
import Theorems.hex_fe.hex_19.Thm_GlobalTheory_IsNef_of_cls_eq
import Theorems.hex_ba.hex_b8.Thm_GlobalTheory_IsNef_of_cls_eq_sum
import Theorems.hex_53.hex_e4.Thm_GlobalTheory_IsPsEff_of_cls_eq
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_1c.hex_12.Thm_GlobalTheory_KS_EpsBundle_decomp
import Theorems.hex_38.hex_66.Thm_GlobalTheory_NefWt_decomp
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap
import Theorems.hex_e7.hex_9e.Thm_GlobalTheory_T_flagSpace_component_smooth_projective_connected
import Theorems.hex_e2.hex_26.Thm_GlobalTheory_T_hodgeBundle_headWeight_nef
import Theorems.hex_f4.hex_d5.Thm_GlobalTheory_T_hodgeBundle_tailWeight_nef
import Theorems.hex_a2.hex_4f.Thm_GlobalTheory_T_hodgeBundle_unitWeight_nef
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_b1.hex_ac.Thm_GlobalTheory_exists_isAmpleLB_of_isProjOver
import Theorems.hex_55.hex_0c.Thm_GlobalTheory_isNef_triv
import Theorems.hex_1f.hex_cd.Thm_PI_KoszulExact_decomp
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.HermTools GlobalTheory.Adelic GlobalTheory.CompHS GlobalTheory.CovTop
open GlobalTheory.AllWt (Psi wtOf cuspOn latOn normOn petOn GoodOn GoodW bergOn framesOn)
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.FlagTan (dimFlag)
open GlobalTheory.HSApp
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NefWt
namespace GlobalTheory.NefWt
theorem _root_.solution : _root_.GlobalTheory.CovTop.Hypotheses'' → GlobalTheory.Published.NefNumerics → GlobalTheory.Published.SemiAbelianLieSeminegative → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (TF : TorFlag Xo c) (Z : Comp Xo c), FnAlgClosed Xo c → ∀ la : AllWt.Weight Dw, GapGe 0 la → letI := algebraΓOfHom (str₀ TF.X Z); IsNef c.F (L₀ TF.X Z la) := by
  intro hPr hNN hSA E _ _ _ H Dw l Xo c TF Z hF la hla
  letI := algebraΓOfHom (str₀ TF.X Z)
  classical
  obtain ⟨-, hproj, -⟩ := GlobalTheory.T.flagSpace_component_smooth_projective_connected E H Dw l Xo c TF Z hF
  obtain ⟨A, hA⟩ := exists_isAmpleLB_of_isProjOver hproj
  let C := common₀ TF.X Z
  let φ := AddMonoidHom.mk' (fun a => cls (L₀ TF.X Z a) (C.isLB a)) (cls_common_add C)
  have hφ : ∀ a, cls (L₀ TF.X Z a) (C.isLB a) = φ a := fun _ => rfl
  have nef0 : ∀ a, φ a = 0 → IsNef c.F (L₀ TF.X Z a) := fun a h =>
    (isNef_triv c.F _).of_cls_eq (C.isLB a) (by rw [hφ, h]; rfl)
  by_cases hN : 0 < Dw.p + Dw.q
  swap
  · refine nef0 la ?_
    have : la = 0 := funext fun τ => funext fun i => absurd i.2 (by omega)
    rw [this, map_zero]
  have key : la = _ := decomp la hla hN
  let cτ : Psi H → ℤ := fun τ => la τ ⟨Dw.p + Dw.q - 1, by omega⟩ +
      ∑ k ∈ Finset.range (Dw.p + Dw.q - 1), if Dw.p ≤ k then gap (la τ) k else 0
  let W : (Psi H × ℕ) ⊕ (Psi H × Bool) → AllWt.Weight Dw := Sum.elim (fun y : Psi H × ℕ => piece Dw y.1 y.2)
    (fun y : Psi H × Bool => unitWt y.1 (if y.2 then 1 else -1))
  have hP : ∀ x, IsNef c.F (L₀ TF.X Z (W x)) := by
    rintro (⟨τ, k⟩ | ⟨τ, b⟩)
    · show IsNef c.F (L₀ TF.X Z (piece Dw τ k))
      unfold piece
      split_ifs with h1 h2
      · exact _root_.GlobalTheory.T.hodgeBundle_headWeight_nef hSA hPr hNN E H Dw l Xo c TF Z hF τ k h2
      · exact _root_.GlobalTheory.T.hodgeBundle_tailWeight_nef hSA hPr hNN E H Dw l Xo c TF Z hF τ k (not_lt.1 h2) h1
      · exact nef0 0 (map_zero φ)
    · cases b
      · exact (_root_.GlobalTheory.T.hodgeBundle_unitWeight_nef hPr hNN E H Dw l Xo c TF Z hF τ).2
      · exact (_root_.GlobalTheory.T.hodgeBundle_unitWeight_nef hPr hNN E H Dw l Xo c TF Z hF τ).1
  refine IsNef.of_cls_eq_sum ((Finset.univ ×ˢ Finset.range (Dw.p + Dw.q - 1)).disjSum Finset.univ) hP
    (Sum.elim (fun y : Psi H × ℕ => (gap (la y.1) y.2).toNat)
      (fun y : Psi H × Bool => if y.2 then (cτ y.1).toNat else (-cτ y.1).toNat)) hA (C.isLB la) ?_
  rw [hφ]
  conv_lhs => rw [key]
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_nsmul]
  rcases x with ⟨τ, k⟩ | ⟨τ, b⟩ <;> rfl
end GlobalTheory.NefWt
