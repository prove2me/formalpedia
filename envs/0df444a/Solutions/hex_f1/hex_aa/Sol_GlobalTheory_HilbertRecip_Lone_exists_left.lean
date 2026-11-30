-- Prove2me | solution 1 for GlobalTheory.HilbertRecip.Lone.exists_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:37:25.065514+00:00
-- url     : https://prove2.me/submissions/bc41e485-8ace-4cb1-95d6-47c0a3955de5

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
import Theorems.hex_15.hex_78.Thm_GlobalTheory_HilbertRecip_mem_nrm_of_sqr
import Theorems.hex_25.hex_71.Thm_GlobalTheory_HilbertRecip_mem_sqr_of_isSquare
import Theorems.hex_3c.hex_db.Thm_GlobalTheory_HilbertRecip_mem_nrm_of_eq
import Theorems.hex_0a.hex_f9.Thm_GlobalTheory_HilbertRecip_neg_mem_nrm
import Theorems.hex_2c.hex_24.Thm_GlobalTheory_HilbertRecip_hs_comm
import Theorems.hex_71.hex_41.Thm_GlobalTheory_HilbertRecip_hs_mul_right
import Theorems.hex_df.hex_76.Thm_GlobalTheory_HilbertRecip_hs_mul_self
import Theorems.hex_41.hex_cd.Thm_GlobalTheory_HilbertRecip_exists_coords
import Theorems.hex_fc.hex_98.Thm_GlobalTheory_HilbertRecip_hs_of_add
import Theorems.hex_bc.hex_80.Thm_GlobalTheory_HilbertRecip_hs_sq_right
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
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
open GlobalTheory GlobalTheory.HilbertRecip
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.HilbertRecip
namespace Lone
theorem _root_.solution {p : Place F} (hp : Lone p) {b : Fˣ} (hb : b ∉ sqr p) :
    ∃ c : Fˣ, c ∉ nrm p b ∧ ∀ q, q ≠ p → c ∈ nrm q b := by
  obtain ⟨a, d, had, hq⟩ := hp
  suffices h : ∃ c : Fˣ, ∀ q, hs q c b = hs q a d by
    obtain ⟨c, hc⟩ := h
    refine ⟨c, ?_, fun q hq' => ?_⟩
    · rw [← hs_eq_neg_one_iff, hc, hs_eq_neg_one_iff]
      exact had
    · rw [← hs_eq_one_iff, hc, hs_eq_one_iff]
      exact hq q hq'
  have hdns : ¬ IsSquare (d : F) := fun h' => had (mem_nrm_of_sqr (mem_sqr_of_isSquare p h') a)
  obtain ⟨x₀, x₁, y₀, y₁, ha, h0⟩ := exists_coords hb hq
  have hN1 : x₁ ^ 2 - d * y₁ ^ 2 ≠ 0 := by
    intro h1
    apply had
    have hy : y₁ = 0 := by
      by_contra hy
      exact hdns ⟨x₁ / y₁, by
        rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hy hy)]
        linear_combination -h1⟩
    have hx : x₁ = 0 := by
      subst hy
      simpa using h1
    exact mem_nrm_of_eq p (x := x₀) (y := y₀) (by rw [ha, hx, hy]; ring)
  by_cases hN0 : x₀ ^ 2 - d * y₀ ^ 2 = 0
  · have hy : y₀ = 0 := by
      by_contra hy
      exact hdns ⟨x₀ / y₀, by
        rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hy hy)]
        linear_combination -hN0⟩
    have hx : x₀ = 0 := by
      subst hy
      simpa using hN0
    refine ⟨d, fun q => ?_⟩
    have hbW : b = a * Units.mk0 _ hN1 * ((Units.mk0 _ hN1)⁻¹) ^ 2 := by
      ext
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0]
      rw [ha, hx, hy]
      field_simp
      ring
    rw [hbW, hs_sq_right, hs_mul_right, hs_comm q d a, hs_comm q d (Units.mk0 _ hN1),
      hs_eq_one_iff.2 (mem_nrm_of_eq q (a := Units.mk0 _ hN1) (δ := d) (x := x₁) (y := y₁) (by simp)), mul_one]
  · have huw : (x₀ ^ 2 - d * y₀ ^ 2) * (x₁ ^ 2 - d * y₁ ^ 2) = -(d * (x₀ * y₁ - x₁ * y₀) ^ 2) := by
      linear_combination (x₀ * x₁ - d * (y₀ * y₁)) * h0
    have hs0 : x₀ * y₁ - x₁ * y₀ ≠ 0 := fun h' =>
      mul_ne_zero hN0 hN1 (by rw [huw, h']; ring)
    have E1 : ((Units.mk0 _ hN0 : Fˣ) : F) + ((b * Units.mk0 _ hN1 : Fˣ) : F) = a := by
      simp only [Units.val_mul, Units.val_mk0]
      rw [ha]
    have E2 : -(Units.mk0 _ hN0 * (b * Units.mk0 _ hN1)) = b * d * (Units.mk0 _ hs0) ^ 2 := by
      ext
      simp only [Units.val_neg, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0]
      linear_combination (-(b : F)) * huw
    have E3 : Units.mk0 _ hN1 = (d * -Units.mk0 _ hN0) * (Units.mk0 _ hs0 * (Units.mk0 _ hN0)⁻¹) ^ 2 := by
      ext
      simp only [Units.val_neg, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
        Units.val_mk0]
      have hinv : (x₀ ^ 2 - d * y₀ ^ 2) * (x₀ ^ 2 - d * y₀ ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hN0
      linear_combination ((x₀ ^ 2 - d * y₀ ^ 2) * ((x₀ ^ 2 - d * y₀ ^ 2)⁻¹) ^ 2) * huw +
        (-(x₁ ^ 2 - d * y₁ ^ 2) * (1 + (x₀ ^ 2 - d * y₀ ^ 2) * (x₀ ^ 2 - d * y₀ ^ 2)⁻¹)) * hinv
    refine ⟨Units.mk0 _ hN0 * a, fun q => ?_⟩
    have e1 : hs q (Units.mk0 _ hN0) (b * Units.mk0 _ hN1) = hs q a b * hs q a d := by
      rw [hs_of_add q E1, E2, hs_comm, hs_sq_right, hs_mul_right]
    have e2 : hs q (Units.mk0 _ hN0) (Units.mk0 _ hN1) = 1 := by
      rw [E3, hs_sq_right, hs_mul_right, hs_comm q _ (-Units.mk0 _ hN0),
        hs_eq_one_iff.2 (neg_mem_nrm q (Units.mk0 _ hN0)), mul_one]
      exact hs_eq_one_iff.2 (mem_nrm_of_eq q (a := Units.mk0 _ hN0) (δ := d) (x := x₀) (y := y₀) (by simp))
    rw [hs_mul_right, e2, mul_one] at e1
    rw [hs_mul_left, e1, mul_comm (hs q a b), mul_assoc, hs_mul_self, mul_one]
end Lone
end GlobalTheory.HilbertRecip
