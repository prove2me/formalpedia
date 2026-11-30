-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.isEllipticAt_opS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:26:45.75167+00:00
-- url     : https://prove2.me/submissions/56289693-0e2c-491b-ace8-437ba02bba08

import Mathlib
import Definitions.hex_bf.hex_dd.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticSmooth
import Definitions.hex_82.hex_e9.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticDiffOp
import Theorems.hex_c3.hex_b7.Thm_GroundTheory_Automorphic_Sobolev_hasOrder_smulLeft_iteratedLineDeriv
import Theorems.hex_9b.hex_a2.Thm_GroundTheory_Automorphic_Sobolev_isLocal_smulLeft_iteratedLineDeriv
import Theorems.hex_17.hex_3e.Thm_GroundTheory_Automorphic_Sobolev_exists_prinOp_eq
import Theorems.hex_0c.hex_63.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_sum
import Theorems.hex_c1.hex_3f.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_sum
import Theorems.hex_1f.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_OpBound_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {n : ℕ}
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {m : ℕ} (A : Finset (Fin n → ℕ))
    (b : (Fin n → ℕ) → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (hA : ∀ α ∈ A, mabs α ≤ m)
    (y : EuclideanSpace ℝ (Fin n))
    (hsymb : ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 →
      ∑ α ∈ A with mabs α = m, b α y * (mpow α ξ : ℂ) ≠ 0) :
    IsEllipticAt (opS A b) m y := by
  classical
  obtain ⟨k, a', w', hP, hσ⟩ := exists_prinOp_eq (m := m) (A.filter fun α ↦ mabs α = m)
    (fun α hα ↦ (Finset.mem_filter.1 hα).2) b
  refine ⟨k, a', w', ∑ α ∈ A with ¬ mabs α = m, smulLeftCLM ℂ (b α : EuclideanSpace ℝ (Fin n) → ℂ) ∘L
    iteratedLineDerivOpCLM ℂ 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) (mdir α ∘ Fin.rev), ?_, ?_, ?_, ?_⟩
  · rw [hP, opS, Finset.sum_filter_add_sum_filter_not]
  · refine HasOrder.sum _ fun α hα ↦ hasOrder_smulLeft_iteratedLineDeriv _ _ ?_
    obtain ⟨hαA, hne⟩ := Finset.mem_filter.1 hα
    have : mabs α + 1 ≤ m := by have := hA α hαA; omega
    have : ((mabs α + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast this
    push_cast at this; linarith
  · exact IsLocal.sum _ fun α _ ↦ isLocal_smulLeft_iteratedLineDeriv _ _
  · intro ξ hξ; rw [hσ]; exact hsymb ξ hξ
end GroundTheory.Automorphic.Sobolev
