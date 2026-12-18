-- Prove2me | solution 1 for GlobalTheory.CuspBlock.block_bridge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T04:07:42.669088+00:00
-- url     : https://prove2.me/submissions/3a8aa3a6-a19a-4fb6-bfaa-07066fa7d7b6

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_99.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsGenericIffIsGenericFor_8a4406ca3ef79c9c
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRankLeSkewSignature
import Definitions.hex_3b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSplitChartSplitChart
import Definitions.hex_ca.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTop
import Definitions.hex_77.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripSizesSum
import Definitions.hex_43.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolDataSoExistsBlockSplittingStatement
import Definitions.hex_bd.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameLocalLanglandsUnitaryStatement
import Definitions.hex_8f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetInducedCharFiltrationStatement
import Definitions.hex_c0.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSubquotientTransport
import Definitions.hex_40.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralRationalFrameExpansion
import Theorems.hex_47.hex_c3.Thm_P2M_GlobalTheory_CuspBlock_isHermND_skew__1525a27bf6c6
import Theorems.hex_64.hex_88.Thm_GlobalTheory_CuspBlock_exists_blockStart
import Theorems.hex_43.hex_be.Thm_GlobalTheory_CuspBlock_unram_transport
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_69.hex_e1.Thm_Formalism_FourierDecayAlt_P_A6x9_hb1
import Theorems.hex_c7.hex_aa.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_left
import Theorems.hex_b4.hex_e9.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_right
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_a8.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_lt
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_61.hex_01.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_lt
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_79.hex_62.Thm_Formalism_FourierDecayAlt_P_RecText_geo
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_0a.hex_9f.Thm_GlobalTheory_FieldTransportInd_exists_subquotient_transport
import Theorems.hex_0f.hex_a4.Thm_GlobalTheory_GlEmbed_hQ
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_d4.hex_81.Thm_GlobalTheory_HolDS_IsHolChamber_lt
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_6f.hex_96.Thm_GlobalTheory_SmGL_isSmoothChar_of_isUnram
import Theorems.hex_d4.hex_88.Thm_GlobalTheory_SmGL_isSmooth_parInd
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_10.hex_71.Thm_GlobalTheory_T_jacquet_induced_char_filtration
import Theorems.hex_e1.hex_57.Thm_GlobalTheory_T_pol_data_so_exists_block_splitting
import Theorems.hex_c5.hex_54.Thm_GlobalTheory_T_witt_frame_local_langlands_unitary
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_dc.hex_7b.Thm_GlobalTheory_WittBound_wittIndex_le
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
import Theorems.hex_57.hex_6e.Thm_P2M_GlobalTheory_Grow_ModGrowth__right_4ead7db9ff11
import Theorems.hex_88.hex_25.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_hc1
import Theorems.hex_53.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_hc2
import Theorems.hex_61.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_GS_hcc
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
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
  GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability GlobalTheory.CuspBlock GlobalTheory.LFun.SplitTie
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CuspBlock
namespace GlobalTheory.CuspBlock
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [IsTotallyComplex E] [Algebra F E] (σ : E →ₐ[F] E)
    (hσ : ∀ x, σ (σ x) = x) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E)
    (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), GlobalTheory.ThK.KP → IsTriple B G X om om' →
    ∀ (c : E) (hc : c ≠ 0), σ c = -c → ∀ Φ ∈ GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁,
      ∀ (r : ℕ) (Xf Yf : Matrix (Fin (a + a')) (Fin r) E), IsWittFrame σ (c • G.W.J.map σ) Xf Yf →
        ∀ K, IsMaxCpt σ (c • G.W.J.map σ) K →
          IsAut σ (c • G.W.J.map σ) K (fun x => G.M'.I om' Φ ((toGAd hσ G.W.J hc).symm x)) →
          ∀ (S : Finset (Fin r)) (φc : GAd σ (c • G.W.J.map σ) → ℂ),
            GlobalTheory.StdPar.IsCuspComp σ (c • G.W.J.map σ) Xf Yf S K (fun x => G.M'.I om' Φ ((toGAd hσ G.W.J hc).symm x)) φc →
            φc ≠ 0 → ∀ k ∈ S, ∀ i : Fin r, i < k → (∀ j : Fin r, i ≤ j → j < k → j ∉ S) →
              ∃ (w : HeightOneSpectrum (𝓞 E)) (x x' : ℕ) (τ : GlobalTheory.CuspRep.CuspSub E (x + x'))
                (χ₁ χ₂ : (w.adicCompletion E)ˣ →* ℂˣ) (s₁ s₂ : ℝ),
                2 ≤ x + x' ∧ GlobalTheory.SplitWeil.IsUnram χ₁ ∧ GlobalTheory.SplitWeil.IsUnram χ₂ ∧
                (∀ u, ‖(χ₁ u : ℂ)‖ = 1) ∧ (∀ u, ‖(χ₂ u : ℂ)‖ = 1) ∧ (x = 1 → x' = 1 → 1 < |s₁ - s₂|) ∧
                ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
                  (Q : Representation ℂ (GL (Fin (x + x')) (w.adicCompletion E)) V),
                  GlobalTheory.SmGL.IsSubquotient Q (GlobalTheory.SmGL.prod₂
                    (GlobalTheory.SmGL.detRep (Fin x) (χ₁ * GlobalTheory.SmGL.absPow (w.adicCompletion E) (s₁ : ℂ)))
                    (GlobalTheory.SmGL.detRep (Fin x') (χ₂ * GlobalTheory.SmGL.absPow (w.adicCompletion E) (s₂ : ℂ)))) ∧
                  ∃ f : Q.IntertwiningMap (τ.locRep w), f ≠ 0 := by
  intro F E _ _ _ _ _ _ σ hσ B a a' G X om om' hKP hT c hc hcs Φ hΦ r Xf Yf hW K hK hAut S φc hφc hne k hk i hik hgap
  have hcm : IsCMExt F E σ := hT.base.cm
  have hJ : IsHermND σ (c • G.W.J.map σ) := isHermND_skew' hσ hT.geo.hW hc hcs
  obtain ⟨B₀, hB₀⟩ := GlobalTheory.T.witt_frame_local_langlands_unitary hKP hKP.cuspidalSpectrumGL F E σ hcm (a + a') (c • G.W.J.map σ) hJ r Xf Yf hW hKP.automorphicFormsUnitary.2 B.v₁ B.τ₁
  obtain ⟨b, hb, χ, hbab, hunr, hunit, m, T, x, hTi, hsum⟩ := GlobalTheory.T.pol_data_so_exists_block_splitting F E σ hσ B a a' G X om om' hKP hT c hc hcs Φ hΦ B₀
  obtain ⟨l, hli, hl0, hlt⟩ := exists_blockStart S i
  obtain ⟨d, hd⟩ : ∃ d, d = k.val + 1 - l := ⟨_, rfl⟩
  have hik' : i.val < k.val := hik
  have hd1 : 1 ≤ d := by omega
  have hgap' : ∀ j : Fin r, l ≤ j.val → j.val + 1 < l + d → j ∉ S := by
    intro j hlj hjd hjS
    by_cases hji : j < i
    · have := hlt j hjS hji
      omega
    · exact hgap j (not_lt.1 hji) (show j.val < k.val by omega) hjS
  obtain ⟨hld, τ, W', _, _, Q, hQ, f, hf⟩ := hB₀ K hK _ hAut _ (pairInd (Fv F B.v₁) b hb χ) (isSmooth_parInd _ _) m T x hTi
    hsum S φc hφc hne l d hd1 hgap' ⟨k, hk, by omega⟩ hl0
  obtain ⟨x₁, x₂, c₁, c₂, hx, s₁, s₂, hcc, hs, V', _, _, Q', hQ', f', hf'⟩ :=
    GlobalTheory.T.jacquet_induced_char_filtration hKP.geometricLemmaFiltration (Fv F B.v₁) (a + a') b hb χ (fun j => isSmoothChar_of_isUnram (hunr j)) l d hld _
      _ W' Q hQ f hf
  subst hx
  obtain ⟨V'', _, _, Q'', hQ'', f'', hf''⟩ := GlobalTheory.FieldTransportInd.exists_subquotient_transport F E B.v₁ B.τ₁ x₁ x₂ (χ 0) (χ 1) s₁ s₂ _ (τ.locRep (splitPrime B.τ₁))
    V' Q' hQ' f' hf'
  have hwitt := GlobalTheory.WittBound.wittIndex_le F E σ B (a + a') G.W (a + a' - (G.p + G.q)) (G.p + G.q) hT.base hT.geo.hW c hc hcs
    r Xf Yf hW
  have heB := hT.geo.eBig
  have hlt' := hT.geo.lt
  have hkr : k.val < r := k.isLt
  refine ⟨splitPrime B.τ₁, x₁, x₂, τ, _, _, s₁, s₂, by omega, unram_transport F E B.v₁ B.τ₁ _ (hunr 0),
    unram_transport F E B.v₁ B.τ₁ _ (hunr 1), fun u => hunit 0 _, fun u => hunit 1 _, ?_, V'', _, _, Q'', hQ'', f'', hf''⟩
  intro h1 h2
  subst h1 h2
  have hab : 4 * (G.p + G.q) + 4 ≤ a - a' := by omega
  have hab' : 4 * ((G.p : ℝ) + G.q) + 4 ≤ (a : ℝ) - a' := by
    have := (Nat.cast_le (α := ℝ)).2 hab
    push_cast [Nat.cast_sub hlt'.le] at this
    linarith
  have hl2 : l + 2 ≤ G.p + G.q := by omega
  have hl2' : (l : ℝ) + 2 ≤ (G.p : ℝ) + G.q := by exact_mod_cast hl2
  have hcc' : (c₁ : ℝ) + c₂ = l := by exact_mod_cast hcc
  have hc1 : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
  have hc2 : (0 : ℝ) ≤ c₂ := Nat.cast_nonneg _
  push_cast at hs hab' hl2'
  rcases hbab with ⟨hb0, hb1⟩ | ⟨hb0, hb1⟩ <;> rw [hb0, hb1] at hs
  · rw [hs, lt_abs]; right; linarith
  · rw [hs, lt_abs]; left; linarith
end GlobalTheory.CuspBlock
