-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.Basis.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T00:01:19.247263+00:00
-- url     : https://prove2.me/submissions/a106bd8c-9516-47e5-b426-39b4c8845345

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_ba.hex_58.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ThetaFunctionArchimedeanFrameStatement
import Definitions.hex_d7.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ThetaMultiplierQuadraticCharacterStatement
import Definitions.hex_83.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PolarizedDataFieldExtensionStatement
import Definitions.hex_b6.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionSupNormFieldExtension
import Definitions.hex_be.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionValueUniqueBaseChangeStatement
import Definitions.hex_34.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFullTorsionNumberFieldStatement
import Definitions.hex_e7.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionValueIntegral
import Definitions.hex_3c.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionDivisibleByDenominatorStatement
import Definitions.hex_64.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionFieldExtensionExistsStatement
import Definitions.hex_61.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TorsionValueNormEqThetaNorm
import Definitions.hex_39.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaFunctionSupBoundStatement
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_d1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MeetsOpensOfSeparatesSections
import Definitions.hex_54.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RepTransport
import Definitions.hex_59.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsThetaSectionsBounded
import Theorems.hex_c5.hex_d7.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Basis_ptO_nsmul
import Theorems.hex_ae.hex_c2.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Basis_ptO_eq_one
import Theorems.hex_a6.hex_4e.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Basis_sub_mem_of_pt
import Theorems.hex_82.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Basis_mem_of_ptO_eq_one
import Theorems.hex_e6.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Basis_nrm_congr
import Theorems.hex_df.hex_e5.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Basis_theta_ne_zero
import Theorems.hex_85.hex_f6.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Sl_Basis_exists_param__873f908e4cda
import Theorems.hex_6c.hex_b7.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Basis_baseF_eq
import Theorems.hex_8a.hex_59.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Basis_ptAt_left
import Theorems.hex_5a.hex_cc.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Basis_ptAt_pow
import Theorems.hex_3f.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Basis_nrm_eq_of_tors
import Theorems.hex_eb.hex_29.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Basis_cast_pt
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_e9.hex_cb.Thm_GlobalTheory_T_theta_function_sup_bound
import Theorems.hex_5b.hex_b5.Thm_GlobalTheory_T_theta_multiplier_quadratic_character
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_dd.hex_01.Thm_ReciprocityTheory_PGsh_Up_u1
import Theorems.hex_7c.hex_66.Thm_ReciprocityTheory_PGsh_Up_u3
import Theorems.hex_95.hex_80.Thm_ReciprocityTheory_PGsh_a0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.Basis
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {L : Type} [Field L] [NumberField L]
  {L' : Type} [Field L'] [NumberField L'] [Algebra L L']
namespace GlobalTheory.CompanionTheory.Ar.Sl.Basis
theorem _root_.solution (D : PPData H L) (D' : PPData H L') (e : D.Ext D') (th : Out.H0 D.t.PP.L 1) {m : ℕ} (hm : 1 ≤ m)
    (hg : D'.g = D.g) {Ix : Type} [Fintype Ix] (x : Ix → (Over.mk (baseF L (RingHom.id L')) ⟶ D.t.G))
    (hx : ∀ i, x i ^ m = 1) (s s' : Ix → Out.H0 D'.t.PP.L (m ^ 2)) (d : Ix → 𝓞 L') (hd : ∀ i, d i ≠ 0)
    (hs : ∀ i j, (s i).f j = constFn D'.t.G.hom _ (d i) * (s' i).f j) (hrel : ∀ i, Rel D D' e th m (x i) (s i) (d i))
    (b : (L →+* ℂ) → ℝ) (hb : ∀ (σ : L →+* ℂ) (a : D.Frame σ) θ, a.IsFn th θ → a.IsThetaMeanSquareNorm θ (b σ))
    (M : (L →+* ℂ) → ℝ) (hS : D.SupLe th M) (σ' : L' →+* ℂ) (a' : D'.Frame σ')
    (hxu : ∀ y : Over.mk (baseF L σ') ⟶ D.t.G, y ^ m = 1 → ∃ i, y.left = spMap σ' ≫ (x i).left)
    (a0 : ArchFrame D.t.PP (emb (σ'.comp (algebraMap L L'))) D'.g) (hΛ : a0.u.Λ = a'.u.Λ) (hHm : a0.Hm = a'.Hm)
    (hpt : ∀ w, a0.pt w = a'.pt w ≫ e.φ) (θ : (Fin D'.g → ℂ) → ℂ) (hθ : a0.IsFn th θ) (hθ' : a'.IsTheta 1 θ)
    (f : Ix → (Fin D'.g → ℂ) → ℂ) (hf : ∀ i, a'.IsFn (s' i) (f i)) (hf' : ∀ i, a'.IsTheta (m ^ 2) (f i)) :
    (∀ i w, a'.nrm (m ^ 2) (f i) w ≤ M (σ'.comp (algebraMap L L'))) ∧
      ∀ F, a'.IsTheta (m ^ 2) F → ∃ c : Ix → ℂ, F = ∑ i, c i • f i := by
  obtain ⟨u1, u2, u3, -⟩ := GlobalTheory.T.theta_multiplier_quadratic_character _ H L' D' σ' a'
  have hL2 : ∀ {g : ℕ} (_ : g = D.g) (a : ArchFrame D.t.PP (emb (σ'.comp (algebraMap L L'))) g) (θ : (Fin g → ℂ) → ℂ),
      a.IsFn th θ → a.IsThetaMeanSquareNorm θ (b (σ'.comp (algebraMap L L'))) := by
    intro g hg a θ h
    subst hg
    exact hb _ a θ h
  have hSup : ∀ {g : ℕ} (_ : g = D.g) (a : ArchFrame D.t.PP (emb (σ'.comp (algebraMap L L'))) g) (θ : (Fin g → ℂ) → ℂ),
      a.IsFn th θ → ∀ w, a.nrm 1 θ w ≤ M (σ'.comp (algebraMap L L')) := by
    intro g hg a θ h w
    subst hg
    exact hS _ a θ h w
  have hne : θ ≠ 0 := theta_ne_zero a0 (hL2 hg a0 θ hθ)
  choose r hr using fun i => exists_param' a0 (baseF_eq σ') (ptAt D (x i) σ')
  have h := GlobalTheory.T.theta_function_sup_bound a' u1 u2 u3 m θ Ix r f hm hθ' hne ?_ ?_ hf' ?_
  · refine ⟨fun i w => ?_, h.2⟩
    rw [h.1 i w, ← nrm_congr a0 a' hHm]
    exact hSup hg a0 θ hθ _
  · intro w hw
    rw [← hΛ] at hw ⊢
    have hw1 : ptO a0 w ^ m = 1 := by
      rw [← ptO_nsmul]
      apply ptO_eq_one
      rwa [← Nat.cast_smul_eq_nsmul ℂ]
    obtain ⟨y, hy, hym⟩ := cast_pt (baseF_eq σ').symm (ptO a0 w)
    obtain ⟨i, hi⟩ := hxu y (hym m hw1)
    refine ⟨i, ?_⟩
    exact sub_mem_of_pt a0 (by rw [hr i, ptAt_left, ← hi, hy]; rfl)
  · intro i
    rw [← hΛ, Nat.cast_smul_eq_nsmul ℂ]
    obtain ⟨y, hy, hym⟩ := cast_pt (baseF_eq σ') (ptAt D (x i) σ')
    have h1 : y = ptO a0 (r i) := Over.OverMorphism.ext (by rw [hy]; exact (hr i).symm)
    apply mem_of_ptO_eq_one
    rw [ptO_nsmul, ← h1]
    exact hym m (ptAt_pow D (x i) (hx i) σ')
  · intro i w N hN hw
    exact nrm_eq_of_tors D D' e th hm hg (x i) (hx i) (s i) (s' i) (d i) (hd i) (hs i) (hrel i) σ' a' a0 hpt hHm θ hθ
      (f i) (hf i) (r i) ((hr i).trans (ptAt_left D (x i) σ')) w N hN hw
end GlobalTheory.CompanionTheory.Ar.Sl.Basis
