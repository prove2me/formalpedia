-- Prove2me | solution 1 for GlobalTheory.LieGenStep.map_fockDeg_add_two_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:43:23.507763+00:00
-- url     : https://prove2.me/submissions/950e59d6-552c-4b6d-9e58-68059885d842

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_99.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KEqOnId
import Definitions.hex_52.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartCompactStableStatement
import Definitions.hex_ab.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartFiniteDimensionalStatement
import Definitions.hex_94.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLinePolynomialEquivarianceStatement
import Definitions.hex_f3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixPartEqBotOfLt
import Definitions.hex_3d.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartLeFixedPartImage
import Definitions.hex_1f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedModelThetaRestriction
import Definitions.hex_78.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDegreeSpaceFiniteDimensionalStatement
import Definitions.hex_42.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionPreservesLintegralStatement
import Definitions.hex_47.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedFockDegreeSpanStatement
import Definitions.hex_4f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDegreeOddMapLeStatement
import Definitions.hex_ad.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPolynomialLinesInvarianceStatement
import Definitions.hex_55.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDegreeEvenMapLe
import Theorems.hex_d8.hex_94.Thm_GlobalTheory_LieGenStep_exists_kFix_map_eq
import Theorems.hex_1f.hex_44.Thm_GlobalTheory_LieGenStep_fixDeg_le_lowDegInf
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_b7.hex_e8.Thm_GlobalTheory_IndLine_fockDeg_le_pol
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_2e.hex_c6.Thm_GlobalTheory_T_fixed_fock_degree_span
import Theorems.hex_0f.hex_2b.Thm_GlobalTheory_T_fock_degree_odd_map_le
import Theorems.hex_50.hex_d5.Thm_GlobalTheory_T_real_line_polynomial_equivariance
import Theorems.hex_d3.hex_06.Thm_GlobalTheory_T_theta_polynomial_lines_invariance
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LieGenStep
namespace GlobalTheory.LieGenStep
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W)
    (R : RealMaps F a a') (Rf : FinMaps F a a'), IsMatched B G X om om' R Rf →
      ∀ j : ℕ, (fockDeg G.M B.ψ B.emb (lowDegInf B G.M R.p + 2 * j + 2)).map R.p ≤
        (fockDeg G.M B.ψ B.emb (lowDegInf B G.M R.p + 2 * j)).map R.p ⊔
          Submodule.span ℂ {x : R.Pi | ∃ γ ∈ Lines σ G.W, ∃ f ∈ fockDeg G.M B.ψ B.emb (lowDegInf B G.M R.p + 2 * j),
            ∃ f₁ : SInf F (Fin a × Fin (a + a')), ActsD (evI F) (fun t => om (1, γ (Multiplicative.ofAdd t))) f f₁ ∧ x = R.p f₁} := by
  intro hKP F E _ _ _ _ _ σ B a a' G X om om' R Rf hM j
  set T := (fockDeg G.M B.ψ B.emb (lowDegInf B G.M R.p + 2 * j)).map R.p ⊔
    Submodule.span ℂ {x : R.Pi | ∃ γ ∈ Lines σ G.W, ∃ f ∈ fockDeg G.M B.ψ B.emb (lowDegInf B G.M R.p + 2 * j),
      ∃ f₁ : SInf F (Fin a × Fin (a + a')), ActsD (evI F) (fun t => om (1, γ (Multiplicative.ofAdd t))) f f₁ ∧
        x = R.p f₁} with hTdef
  have hodd := GlobalTheory.T.fock_degree_odd_map_le hKP F E σ B a a' G X om om' R Rf hM j
  have hpol := GlobalTheory.T.real_line_polynomial_equivariance hKP F E σ B a a' G X om om' hM.triple
  have hpol' := GlobalTheory.T.theta_polynomial_lines_invariance hKP F E σ B a a' G X om om' hM.triple
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨f₀, hf₀, hfix, hpe⟩ := exists_kFix_map_eq hM _ f hf
  rw [← hpe]
  have hm : fixDeg B G.M om ≤ lowDegInf B G.M R.p + 2 * j + 1 := by
    have := fixDeg_le_lowDegInf hM
    omega
  have hf₀' : f₀ ∈ fockDeg G.M B.ψ B.emb (lowDegInf B G.M R.p + 2 * j + 1 + 1) := hf₀
  have hspan := GlobalTheory.T.fixed_fock_degree_span hKP F E σ B a a' G X om om' R Rf hM _ hm f₀ hf₀' hfix
  have hS : ({g | g ∈ fockDeg G.M B.ψ B.emb (lowDegInf B G.M R.p + 2 * j + 1) ∧ IsKFix B om g} ∪
      {f₁ | ∃ γ ∈ Lines σ G.W, ∃ g ∈ fockDeg G.M B.ψ B.emb (lowDegInf B G.M R.p + 2 * j + 1), IsKFix B om g ∧
        ActsD (evI F) (fun t => om (1, γ (Multiplicative.ofAdd t))) g f₁}) ⊆ (T.comap R.p : Set _) := by
    rintro y (⟨hy, -⟩ | ⟨γ, hγ, g, hg, -, hd⟩)
    · exact Submodule.mem_sup_left (hodd (Submodule.mem_map_of_mem hy))
    · obtain ⟨g', hg', hpg'⟩ := hodd (Submodule.mem_map_of_mem hg)
      obtain ⟨g₁', -, hd₁, -⟩ := hpol.2.2.1 γ hγ g' (fockDeg_le_pol _ _ _ _ hg')
      have hx : R.p g ∈ (G.M'.Pol B.ψ B.emb).map R.p' := by rw [hM.real.quot'.onto]; trivial
      obtain ⟨f', hf', hpf'⟩ := hx
      obtain ⟨f₁', -, hd', -⟩ := hpol'.2.2.1 γ hγ f' hf'
      have e1 := hM.real.lie γ hγ g (fockDeg_le_pol _ _ _ _ hg) f' hf' y f₁' hd hd' hpf'.symm
      have e2 := hM.real.lie γ hγ g' (fockDeg_le_pol _ _ _ _ hg') f' hf' g₁' f₁' hd₁ hd' (hpg'.trans hpf'.symm)
      show R.p y ∈ T
      rw [e1, ← e2]
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨γ, hγ, g', hg', g₁', hd₁, rfl⟩)
  exact Submodule.span_le.2 hS hspan
end GlobalTheory.LieGenStep
