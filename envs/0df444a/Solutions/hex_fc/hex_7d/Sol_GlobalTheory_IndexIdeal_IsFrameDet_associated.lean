-- Prove2me | solution 1 for GlobalTheory.IndexIdeal.IsFrameDet.associated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T23:37:43.032481+00:00
-- url     : https://prove2.me/submissions/b4d1af46-1a8d-4ae1-b66c-e9b59d853970

import Mathlib
import Definitions.hex_67.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateModuleGramRelationsBlocksOrthogonal
import Definitions.hex_b5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealNormEquationFromLocalAssociatesStatement
import Definitions.hex_47.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateLinearTensorModuleDecompositionStatement
import Definitions.hex_b9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialLatticeEndomorphismLiftStatement
import Definitions.hex_30.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisLatTQuotPure
import Theorems.hex_50.hex_31.Thm_GlobalTheory_IndexIdeal_span_toCompl
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_1d.hex_13.Thm_GlobalTheory_CompHt_FormalChar_LimOf_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_c4.hex_4b.Thm_GlobalTheory_HTLat_isAlt_pairT
import Theorems.hex_49.hex_5a.Thm_GlobalTheory_HTLat_pairT_act
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_6f.hex_fd.Thm_GlobalTheory_PointMap_patT_actT
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_31.hex_2b.Thm_GlobalTheory_SymmetricSemicharacter_neg_eq
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_f2.hex_ed.Thm_GlobalTheory_T_conjugate_linear_tensor_module_decomposition
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
open NumberField GlobalTheory.HTLat GlobalTheory.EigenSplit
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.IndexIdeal
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompHt GlobalTheory.CM GlobalTheory.FlatCM GlobalTheory.PointMap GlobalTheory.GramAt
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {K : Type} [Field K] [NumberField K]
  {ρ : 𝓞 K} {σ₁ : K →+* ℂ} {p q : ℕ}
variable {ℓ : ℕ} [Fact ℓ.Prime] {C : Type} [Field C] {v : Valuation C ℝ≥0} {O : Type} [CommRing O] [Algebra O C]
  (hv : v.Integers O) (ε : Eps ℓ C) (i : K →+* C) (X : CMObj H K ρ σ₁ p q)
variable [IsAlgClosed C] [CharZero C]
variable {hv ε i X}
namespace GlobalTheory.IndexIdeal
namespace IsFrameDet
theorem _root_.solution {δ : ℤ_[ℓ] ⊗[ℤ] 𝓞 E} (h : IsFrameDet hv ε i X δ) {gP : Matrix (Fin p) (Fin p) (𝓞 E)}
    {gQ : Matrix (Fin q) (Fin q) (𝓞 E)} (hg : IsGram X gP gQ) :
    Associated (δ * Algebra.TensorProduct.map (AlgHom.id ℤ_[ℓ] ℤ_[ℓ]) (H.bar : 𝓞 E →+* 𝓞 E).toIntAlgHom δ)
      ((1 : ℤ_[ℓ]) ⊗ₜ[ℤ] (gP.det * gQ.det)) := by
  letI := H.starRing
  obtain ⟨f₁, f₂, f, M, h₁, h₂, h, hM₁, hM₂, rfl⟩ := h
  obtain ⟨hP, hQ, hO⟩ := tateModule_gram_relations_blocks_orthogonal hv ε i X hg
  exact GlobalTheory.T.conjugate_linear_tensor_module_decomposition ℤ_[ℓ] _ (𝓞 E) (toCompl ℓ _) (span_toCompl ℓ _) (H.bar : 𝓞 E →+* 𝓞 E) _ (fun _ => rfl)
    (fun a => star_star a) _ _ _ (pointA hv ε i X true).actT (pointA hv ε i X false).actT (pointB hv ε i X).actT
    (pairT (pointA hv ε i X true).A ε) (pairT (pointA hv ε i X false).A ε) (pairT (pointB hv ε i X).A ε)
    (pointA hv ε i X true).pairT_bijective (pointA hv ε i X false).pairT_bijective (pointB hv ε i X).pairT_bijective
    (pairT_act (pointA hv ε i X true).oA ε) (pairT_act (pointA hv ε i X false).oA ε)
    (pairT_act (pointB hv ε i X).oA ε) _ _ (phiTP hv ε i X) (phiTQ hv ε i X) gP gQ
    (fun a => patT_actT (T := X.A true) hv ε i (X.lin (.inl a)))
    (fun a => patT_actT (T := X.A false) hv ε i (X.lin (.inr a))) hP hQ hO
    (fun a b s t => ((isAlt_pairT (pointB hv ε i X).A ε).neg_eq _ _).symm.trans (neg_eq_zero.2 (hO b a t s)))
    f₁ f₂ f h₁ h₂ h M hM₁ hM₂
end IsFrameDet
end GlobalTheory.IndexIdeal
