-- Prove2me | solution 1 for GlobalTheory.ConjugateType.isWtOn_conjRep_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:34:15.762367+00:00
-- url     : https://prove2.me/submissions/87123844-1e63-40fc-b1ee-ec7556b18e1c

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d3.hex_1d.Def_ReciprocityTheory_DualLattices_FischerSelfNeZero
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_37.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjugateUnitaryKTypeSameWeight
import Theorems.hex_a3.hex_af.Thm_GlobalTheory_ConjugateType_map_star_mem_K
import Theorems.hex_27.hex_4f.Thm_GlobalTheory_ConjugateType_star_exp_mul_I
import Theorems.hex_48.hex_f1.Thm_GlobalTheory_ConjugateType_map_star_diag
import Theorems.hex_7c.hex_b1.Thm_GlobalTheory_ConjugateType_sum_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S Matrix GlobalTheory.CompactHowe
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ConjugateType
variable {k : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace GlobalTheory.ConjugateType
theorem _root_.solution (ε : Fin k → Bool) (σ : Matrix (Fin k) (Fin k) ℂ → (H →L[ℂ] H)) (μ : Fin k → ℝ)
    (v : ConjSp H) :
    IsWtOn (Formalism.REAL.Kset ε) (conjRep σ) μ v ↔ IsWtOn (Formalism.REAL.Kset ε) σ μ (ConjSp.out v) := by
  constructor
  · intro h θ hθ
    have h1 := map_star_mem_K hθ
    rw [map_star_diag] at h1
    have h2 : σ ((Matrix.diagonal fun a => Complex.exp ((((-θ) a : ℝ) : ℂ) * Complex.I)).map star) (ConjSp.out v) =
        starRingEnd ℂ (Complex.exp (((∑ a, μ a * (-θ) a : ℝ) : ℂ) * Complex.I)) • ConjSp.out v := h (-θ) h1
    rw [map_star_diag, star_exp_mul_I, sum_neg, neg_neg, neg_neg] at h2
    exact h2
  · intro h θ hθ
    have h1 := map_star_mem_K hθ
    rw [map_star_diag] at h1
    have h2 := h (-θ) h1
    show σ ((Matrix.diagonal fun a => Complex.exp ((θ a : ℂ) * Complex.I)).map star) (ConjSp.out v) =
        starRingEnd ℂ (Complex.exp (((∑ a, μ a * θ a : ℝ) : ℂ) * Complex.I)) • ConjSp.out v
    rw [map_star_diag, star_exp_mul_I, ← sum_neg]
    exact h2
end GlobalTheory.ConjugateType
