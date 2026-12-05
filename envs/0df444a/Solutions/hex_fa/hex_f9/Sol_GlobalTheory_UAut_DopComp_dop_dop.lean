-- Prove2me | solution 1 for GlobalTheory.UAut.DopComp.dop_dop
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:09:31.3754+00:00
-- url     : https://prove2.me/submissions/b15706b8-6a64-4eae-bce6-c6a582d72730

import Mathlib
import Definitions.hex_ff.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportWordMul
import Definitions.hex_93.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOfIsSm
import Definitions.hex_ae.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DopEqSum
import Theorems.hex_85.hex_b4.Thm_GlobalTheory_UAut_DopComp_dop_eq_sum
import Theorems.hex_a8.hex_43.Thm_GlobalTheory_UAut_DopComp_foldr_sum
import Theorems.hex_cd.hex_92.Thm_GlobalTheory_UAut_DopComp_isSm_sum
import Theorems.hex_bb.hex_e5.Thm_GlobalTheory_UAut_dop_single
import Theorems.hex_61.hex_65.Thm_GlobalTheory_UAut_dop_sum_comb
import Theorems.hex_39.hex_70.Thm_GlobalTheory_UAut_foldr_smul
import Theorems.hex_bf.hex_03.Thm_GlobalTheory_UAut_isSm_foldr
import Theorems.hex_35.hex_6f.Thm_GlobalTheory_UAut_isSm_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.AdelicU GlobalTheory.SiegelSet
open GlobalTheory GlobalTheory.UAut GlobalTheory.UAut.DopComp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
theorem solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (f : GAd σ J → ℂ) (hf : IsSm σ J f)
    (w z : List (ℝ → GAd σ J) →₀ ℂ) (hw : ∀ l ∈ w.support, ∀ γ ∈ l, IsRealLine σ J γ)
    (hz : ∀ l ∈ z.support, ∀ γ ∈ l, IsRealLine σ J γ) :
    IsSm σ J (dop z f) ∧ dop w (dop z f) = dop (wordMul w z) f := by
  have hs : ∀ l ∈ z.support, IsSm σ J (z l • l.foldr lineDer f) :=
    fun l hl => isSm_smul _ (isSm_foldr (hz l hl) hf)
  refine ⟨by rw [dop_eq_sum]; exact isSm_sum _ _ hs, ?_⟩
  rw [dop_eq_sum w, wordMul, Finsupp.sum, dop_sum_comb]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finsupp.sum, dop_sum_comb, dop_eq_sum z, foldr_sum (hw l hl) _ _ hs, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [dop_single, foldr_smul, List.foldr_append]
  funext g
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
