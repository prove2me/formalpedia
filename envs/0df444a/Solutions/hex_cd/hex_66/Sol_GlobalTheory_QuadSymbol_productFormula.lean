-- Prove2me | solution 1 for GlobalTheory.QuadSymbol.productFormula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:36:25.492633+00:00
-- url     : https://prove2.me/submissions/b7512b4b-f5ad-4bd1-9c27-40d1a6325310

import Mathlib
import Definitions.hex_e1.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_SqSubLeNormSub
import Definitions.hex_7b.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSquareMulInfinite
import Definitions.hex_6f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AlmostNormFinDiag
import Definitions.hex_1f.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsApproxModLocalSquares
import Definitions.hex_e1.hex_de.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsLocalNonnormOfNonsquareAdicCompletion
import Definitions.hex_02.hex_44.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RelIndexSquaresSUnitsNumberField
import Definitions.hex_4c.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUnitValuationEqOfAdm
import Definitions.hex_24.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsAdmissibleSupersetFinitePlaces
import Definitions.hex_ce.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsSupersetMemSUnits
import Definitions.hex_9f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsQuadraticSqrtExtensionOfNotSquare
import Definitions.hex_50.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsQuadraticSqrtExtensionBasicFacts
import Definitions.hex_35.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitsSupUnitsLocalNormsSqrtNeTop
import Definitions.hex_44.hex_50.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRingHomAdicCompletionUnder
import Definitions.hex_d7.hex_64.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsAuxiliaryPlacesSquarePatternsSUnits
import Definitions.hex_97.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitsUnionSupLocalSquaresEqTop
import Definitions.hex_a6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSquareOfSUnitLocalSquareFiniteRealPlaces
import Definitions.hex_18.hex_81.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitMemGlobalNormOfMemLocalNorms
import Definitions.hex_88.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasseNormTheoremQuadraticExtension
import Definitions.hex_30.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IndexUnitsLocalSquaresFiniteRealPlacesLe
import Definitions.hex_92.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EvenCardOfNotLone
import Theorems.hex_bf.hex_f1.Thm_GlobalTheory_HilbertRecip_hs_eq_one_iff
import Theorems.hex_b8.hex_06.Thm_GlobalTheory_HilbertRecip_hs_eq_neg_one_iff
import Theorems.hex_dd.hex_53.Thm_GlobalTheory_HilbertRecip_finite_not_mem_nrm
import Theorems.hex_69.hex_57.Thm_GlobalTheory_HilbertRecip_prod_hs
import Theorems.hex_23.hex_27.Thm_GlobalTheory_QuadSymbol_prod_eta_infinite
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_fc.hex_32.Thm_GlobalTheory_QNorm_mem_normSub
import Theorems.hex_8b.hex_e8.Thm_GlobalTheory_QuadSymbol_AlmostNorm_exists_basis_sq
import Theorems.hex_f7.hex_95.Thm_GlobalTheory_QuadSymbol_almostNorm_finDiag
import Theorems.hex_d4.hex_53.Thm_GlobalTheory_QuadSymbol_eta_eq_neg_one_iff
import Theorems.hex_f2.hex_0f.Thm_GlobalTheory_QuadSymbol_eta_eq_one_iff
import Theorems.hex_93.hex_35.Thm_GlobalTheory_QuadSymbol_mem_normGroup_iff_form
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.QNorm GlobalTheory.QuadSymbol.NormIndex
noncomputable section
open GlobalTheory GlobalTheory.QuadSymbol
open GlobalTheory.HilbertRecip
namespace GlobalTheory.QuadSymbol
theorem _root_.solution : ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Algebra.IsQuadraticExtension K L], ProductFormula K L := by
  intro K L _ _ _ _ _ _ t
  refine ⟨almostNorm_finDiag K L t, ?_⟩
  classical
  obtain ⟨δ₀, e, hns, h0, h1⟩ := AlmostNorm.exists_basis_sq K L
  have hδ0 : δ₀ ≠ 0 := by
    rintro rfl
    exact hns ⟨0, by simp⟩
  obtain ⟨δ, rfl⟩ : ∃ δ : Kˣ, (δ : K) = δ₀ := ⟨Units.mk0 δ₀ hδ0, rfl⟩
  have hfin : ∀ v : HeightOneSpectrum (𝓞 K),
      eta K L (v.adicCompletion K) (finDiag K t v) = hs (.inl v) t δ := by
    intro v
    have key : finDiag K t v ∈ normGroup K L (v.adicCompletion K) ↔ t ∈ nrm (.inl v) δ := by
      rw [mem_normGroup_iff_form e h0 h1]
      show _ ↔ t ∈ normSub (algebraMap K (v.adicCompletion K)) (δ : K)
      rw [mem_normSub]
      rfl
    by_cases h : t ∈ nrm (.inl v) δ
    · rw [eta_eq_one_iff.2 (key.2 h), hs_eq_one_iff.2 h]
    · rw [eta_eq_neg_one_iff.2 (fun h' => h (key.1 h')), hs_eq_neg_one_iff.2 h]
  have hF := finite_not_mem_nrm t δ
  have hI : Set.InjOn (Sum.inl : HeightOneSpectrum (𝓞 K) → Place K)
      (Sum.inl ⁻¹' {p : Place K | t ∉ nrm p δ}) := by
    intro a _ b _ h
    exact Sum.inl_injective h
  let Sf : Finset (HeightOneSpectrum (𝓞 K)) := (hF.preimage hI).toFinset
  have hT : ∀ p : Place K, t ∉ nrm p δ → p ∈ Sf.disjSum Finset.univ := by
    rintro (v | σ) hp
    · simp [Sf, hp]
    · simp
  have hprod := prod_hs t δ (Sf.disjSum Finset.univ) hT
  rw [Finset.prod_disjSum] at hprod
  have hfp : (∏ᶠ v : HeightOneSpectrum (𝓞 K), eta K L (v.adicCompletion K) (finDiag K t v)) =
      ∏ v ∈ Sf, hs (.inl v) t δ := by
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := Sf)]
    · exact Finset.prod_congr rfl fun v _ => hfin v
    · intro v hv
      rw [Function.mem_mulSupport, hfin v] at hv
      simp only [Sf, Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_setOf_eq]
      intro hm
      exact hv (hs_eq_one_iff.2 hm)
  rw [etaProd, hfp, prod_eta_infinite e h0 h1 t]
  exact hprod
end GlobalTheory.QuadSymbol
