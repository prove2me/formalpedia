-- Prove2me | solution 1 for GlobalTheory.exists_finset_selfDual_classes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:56:40.163247+00:00
-- url     : https://prove2.me/submissions/0ae77a0b-03ed-45f6-8923-d6028b5744bc

import Mathlib
import Definitions.hex_b2.hex_22.Def_ReciprocityTheory_SemistableReduction_SemiAll
import Definitions.hex_98.hex_1b.Def_ReciprocityTheory_SemistableReduction_SemiDegZ
import Definitions.hex_91.hex_45.Def_ReciprocityTheory_SemistableReduction_LatTest
import Definitions.hex_83.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmApproximationTransference
import Definitions.hex_df.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThickPointHyperbolic
import Definitions.hex_af.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetTypesOfBoundedBases
import Definitions.hex_52.hex_35.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetSelfDualClassesHerm
import Theorems.hex_2a.hex_12.Thm_GlobalTheory_ClassCount_exists_bounded_basis
import Theorems.hex_23.hex_07.Thm_GlobalTheory_ClassCount_exists_finset_classes
import Theorems.hex_af.hex_e3.Thm_GlobalTheory_ClassCount_pow_mul_bound_le_exp
import Theorems.hex_75.hex_a6.Thm_GlobalTheory_ClassCount_herm_transpose
import Theorems.hex_4f.hex_dd.Thm_GlobalTheory_ClassCount_isIntegralElt_iff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_0e.hex_97.Thm_ReciprocityTheory_MultiplicativeHeights_SemiPt_detG_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Module Submodule ReciprocityTheory.MultiplicativeHeights ComplexConjugate
open ReciprocityTheory.ChartRestriction.G.FD (herm cc fdeg dE)
open scoped ComplexOrder MatrixOrder
open GlobalTheory
open ClassCount
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {r : ℕ}
namespace GlobalTheory
theorem _root_.solution (S : HermForm K r) :
    ∃ 𝒮 : Finset (Submodule (𝓞 K) (Fin r → K)),
      (∀ L ∈ 𝒮, IsLattice L ∧ IsSelfDual S L) ∧
      (∀ L, IsLattice L → IsSelfDual S L → ∃ L₀ ∈ 𝒮, ∃ γ : GL (Fin r) K,
        (∀ x y, S.h ((γ : Matrix (Fin r) (Fin r) K) *ᵥ x)
          ((γ : Matrix (Fin r) (Fin r) K) *ᵥ y) = S.h x y) ∧
        (∀ x, x ∈ L₀ ↔ (γ : Matrix (Fin r) (Fin r) K) *ᵥ x ∈ L) ∧
        L = L₀.map ((Matrix.toLin' (γ : Matrix (Fin r) (Fin r) K)).restrictScalars (𝓞 K))) ∧
      (𝒮.card : ℝ) ≤
        (1 + 2 * max 1 ((2 * fdeg K * r : ℝ) ^ 4 * dE K ^ 2 / (4 * fdeg K))) ^
            (2 * fdeg K * r ^ 2) *
          (r * max 1 ((2 * fdeg K * r : ℝ) ^ 4 * dE K ^ 2 / (4 * fdeg K))) ^
            (2 * fdeg K * r ^ 2) ∧
      ∀ ℓ M : ℝ, 16 ≤ fdeg K → 2 ≤ ℓ → Real.log (dE K) ≤ 4 * fdeg K * ℓ → Real.log r ≤ ℓ →
        Real.log (fdeg K) ≤ 2 * ℓ → 0 < M → Real.log M ≤ 30 * ℓ →
        M ^ (2 * fdeg K * r ^ 2) * 𝒮.card ≤ Real.exp (20 * (fdeg K * r * ℓ) ^ 2) ∧
        Real.log (M ^ (2 * fdeg K * r ^ 2) * 𝒮.card) ≤ 41 * (fdeg K * r * ℓ) ^ 2 := by
  obtain ⟨𝒮, h1, h2, h3⟩ := exists_finset_classes (G := S.Gᵀ) {L | IsLattice L ∧ IsSelfDual S L}
    (B := max 1 ((2 * fdeg K * r : ℝ) ^ 4 * dE K ^ 2 / (4 * fdeg K))) (by positivity)
    fun L hL => by
      obtain ⟨v, hv, hli, hle⟩ := exists_bounded_basis hL.1 hL.2
      refine ⟨by rw [det_transpose]; exact SemiPt.detG_ne_zero S L hL.1 hL.2,
        fun x hx y hy => ?_, v, hv, hli, fun σ i k => ?_⟩
      · rw [herm_transpose, ← isIntegralElt_iff]
        exact hL.2.1 y hy x hx
      · rw [herm_transpose]
        exact (hle σ k i).trans (le_max_right _ _)
  refine ⟨𝒮, h1, fun L hL hsd => ?_, h3, fun ℓ M hf hℓ hd hr hfℓ hM0 hM => ?_⟩
  · obtain ⟨L₀, hL₀, γ, hγ, hm⟩ := h2 L ⟨hL, hsd⟩
    refine ⟨L₀, hL₀, γ, fun x y => by rw [← herm_transpose, hγ, herm_transpose], hm, ?_⟩
    ext x
    constructor
    · intro hx
      have h : (γ : Matrix (Fin r) (Fin r) K) *ᵥ
          (((γ⁻¹ : GL (Fin r) K) : Matrix (Fin r) (Fin r) K) *ᵥ x) = x := by
        rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
      exact ⟨_, (hm _).2 (h.symm ▸ hx), h⟩
    · rintro ⟨y, hy, rfl⟩
      exact (hm y).1 hy
  · have h : M ^ (2 * fdeg K * r ^ 2) * 𝒮.card ≤ Real.exp (20 * (fdeg K * r * ℓ) ^ 2) :=
      le_trans (mul_le_mul_of_nonneg_left h3 (by positivity))
        (pow_mul_bound_le_exp (fdeg K) r (d := dE K) hf hℓ (abs_nonneg _) hd hr hfℓ hM0.le hM)
    refine ⟨h, ?_⟩
    have h0 := sq_nonneg (fdeg K * r * ℓ)
    rcases (show 0 ≤ M ^ (2 * fdeg K * r ^ 2) * 𝒮.card by positivity).eq_or_lt with h' | h'
    · rw [← h', Real.log_zero]
      positivity
    · linarith [(Real.log_le_iff_le_exp h').2 h]
end GlobalTheory
