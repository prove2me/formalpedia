-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgStartOne.exists_coefs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:16:05.252185+00:00
-- url     : https://prove2.me/submissions/b611cd19-1726-4277-9b97-2b002d7d36ec

import Mathlib
import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_13.hex_09.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_PolynomialNilpotentPath
import Definitions.hex_61.hex_c2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HasCharSub
import Definitions.hex_ab.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsEvalAtOfMem
import Definitions.hex_44.hex_7b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetInitial
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f0.hex_d6.Thm_GlobalTheory_CapHC_glRel_restrict
import Theorems.hex_28.hex_be.Thm_GlobalTheory_CompanionTheory_PolyNilGrad_glRel_Eb
import Theorems.hex_41.hex_11.Thm_GlobalTheory_CompanionTheory_RgCOBlock_capelli_coef_commute
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgStartOne
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.J Formalism.REAL ReciprocityTheory.ChartRestriction.DS GlobalTheory.SmGL GlobalTheory.CompanionTheory.RgTransport
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RgStartOne
theorem _root_.solution (X : GMod n) {A : Matrix (Fin n) (Fin n) ℂ} (B : GradBasis A) :
    ∃ a : Fin 3 → ℕ → Module.End ℂ X.V, (∀ i, a i (dims n B.j i) = 1) ∧
      (∀ i (u : ℂ), qdet (Xb X B i) u = ∑ k ∈ Finset.range (dims n B.j i + 1), u ^ k • a i k) ∧
      (∀ i, 1 ≤ dims n B.j i → a i (dims n B.j i - 1) = ∑ p, Xb X B i p p -
        ((dims n B.j i : ℂ) * ((dims n B.j i : ℂ) - 1) / 2) • 1) ∧
      ∀ i j k l, Commute (a i k) (a j l) := by
  have hX : GlRel (Eb X B) := GlobalTheory.CompanionTheory.PolyNilGrad.glRel_Eb X B
  have hinj : ∀ i : Fin 3, Function.Injective fun p : Fin (dims n B.j i) => stdBlocks (dims n B.j) B.hj ⟨i, p⟩ :=
    fun i => (stdBlocks (dims n B.j) B.hj).injective.comp sigma_mk_injective
  have hne : ∀ (i j : Fin 3) (p : Fin (dims n B.j i)) (r : Fin (dims n B.j j)), i ≠ j →
      stdBlocks (dims n B.j) B.hj ⟨i, p⟩ ≠ stdBlocks (dims n B.j) B.hj ⟨j, r⟩ := by
    intro i j p r hij e
    exact hij (congrArg Sigma.fst ((stdBlocks (dims n B.j) B.hj).injective e))
  have hglr : ∀ i, GlRel (Xb X B i) := fun i => GlobalTheory.CapHC.glRel_restrict hX _ (hinj i)
  have hcm : ∀ i j, i ≠ j → ∀ p q r v, Commute (Xb X B i p q) (Xb X B j r v) := by
    intro i j hij p q r v
    have := hX (stdBlocks (dims n B.j) B.hj ⟨i, p⟩) (stdBlocks (dims n B.j) B.hj ⟨i, q⟩)
      (stdBlocks (dims n B.j) B.hj ⟨j, r⟩) (stdBlocks (dims n B.j) B.hj ⟨j, v⟩)
    rw [if_neg (hne _ _ _ _ hij), if_neg (hne _ _ _ _ (Ne.symm hij)), sub_self] at this
    exact sub_eq_zero.1 this
  exact GlobalTheory.CompanionTheory.RgCOBlock.capelli_coef_commute X.V 3 (dims n B.j) (Xb X B) hglr hcm
end GlobalTheory.CompanionTheory.RgStartOne
