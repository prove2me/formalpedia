-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.exists_diffOp_eq_tupleOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T21:07:44.668233+00:00
-- url     : https://prove2.me/submissions/0c2f1faf-d873-4a48-93f1-cffc94d61a57

import Mathlib
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Definitions.hex_61.hex_ff.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_TupleOp
import Theorems.hex_0d.hex_22.Thm_GroundTheory_Automorphic_Sobolev_mabs_tupleCount
import Theorems.hex_36.hex_a1.Thm_GroundTheory_Automorphic_Sobolev_pdT_eq_pderiv
import Theorems.hex_83.hex_7f.Thm_GroundTheory_Automorphic_Sobolev_prod_eq_mpow
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open scoped ContDiff
open Finset
noncomputable section
variable {n : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {Ω : Set 𝔼} (m : ℕ) (a : (k : ℕ) → (Fin k → Fin n) → 𝔼 → ℂ)
    (ha : ∀ k J, AnalyticOnNhd ℝ (a k J) Ω) :
    ∃ (A : Finset (Fin n → ℕ)) (b : (Fin n → ℕ) → 𝔼 → ℂ), (∀ α ∈ A, mabs α ≤ m) ∧
      (∀ α ∈ A, AnalyticOnNhd ℝ (b α) Ω) ∧
      (∀ x ξ : 𝔼, prinSymbol A b m x ξ = tupleSymbol m a x ξ) ∧
      ∀ u : 𝔼 → ℂ, ContDiff ℝ ∞ u → ∀ x, diffOp A b u x = tupleOp m a u x := by
  classical
  let A : Finset (Fin n → ℕ) :=
    (range (m + 1)).biUnion fun k => univ.image fun J : Fin k → Fin n => tupleCount J
  let b : (Fin n → ℕ) → 𝔼 → ℂ := fun α x =>
    ∑ k ∈ range (m + 1), ∑ J : Fin k → Fin n, if tupleCount J = α then a k J x else 0
  have hmemA : ∀ k ∈ range (m + 1), ∀ J : Fin k → Fin n, tupleCount J ∈ A := fun k hk J =>
    mem_biUnion.2 ⟨k, hk, mem_image_of_mem _ (mem_univ J)⟩
  have hb : ∀ (α : Fin n → ℕ) (x : 𝔼) (z : ℂ), b α x * z = ∑ k ∈ range (m + 1),
      ∑ J : Fin k → Fin n, if tupleCount J = α then a k J x * z else 0 := by
    intro α x z
    simp only [b, sum_mul]
    refine sum_congr rfl fun k _ => sum_congr rfl fun J _ => ?_
    split_ifs <;> simp
  refine ⟨A, b, ?_, ?_, ?_, ?_⟩
  · intro α hα
    obtain ⟨k, hk, hα'⟩ := mem_biUnion.1 hα
    obtain ⟨J, _, rfl⟩ := mem_image.1 hα'
    rw [mabs_tupleCount]
    exact Nat.lt_succ_iff.1 (mem_range.1 hk)
  · intro α _
    have e : b α = ∑ k ∈ range (m + 1), ∑ J : Fin k → Fin n,
        (fun x => if tupleCount J = α then a k J x else 0) := by
      funext x
      simp only [b, Finset.sum_apply]
    rw [e]
    refine Finset.analyticOnNhd_sum _ fun k _ => Finset.analyticOnNhd_sum _ fun J _ => ?_
    by_cases h : tupleCount J = α
    · simpa [h] using ha k J
    · simpa [h] using (analyticOnNhd_const (v := (0 : ℂ)) (s := Ω) (𝕜 := ℝ))
  · intro x ξ
    simp only [prinSymbol, tupleSymbol, hb]
    rw [sum_comm]
    have e2 : ∀ k ∈ range (m + 1), (∑ α ∈ A with mabs α = m, ∑ J : Fin k → Fin n,
        if tupleCount J = α then a k J x * ((mpow α ξ : ℝ) : ℂ) else 0) =
        if k = m then ∑ J : Fin k → Fin n, a k J x * ((mpow (tupleCount J) ξ : ℝ) : ℂ)
        else 0 := by
      intro k hk
      rw [sum_comm]
      split_ifs with hkm
      · refine sum_congr rfl fun J _ => ?_
        rw [sum_ite_eq, if_pos]
        exact mem_filter.2 ⟨hmemA k hk J, by rw [mabs_tupleCount, hkm]⟩
      · refine sum_eq_zero fun J _ => ?_
        rw [sum_ite_eq, if_neg]
        intro h
        have := (mem_filter.1 h).2
        rw [mabs_tupleCount] at this
        exact hkm this
    rw [sum_congr rfl e2, sum_ite_eq' (range (m + 1)) m, if_pos (self_mem_range_succ m)]
    refine sum_congr rfl fun J _ => ?_
    rw [prod_eq_mpow]
  · intro u hu x
    simp only [diffOp, hb]
    rw [sum_comm]
    refine sum_congr rfl fun k hk => ?_
    rw [sum_comm]
    refine sum_congr rfl fun J _ => ?_
    rw [sum_ite_eq, if_pos (hmemA k hk J), pdT_eq_pderiv hu]
end GroundTheory.Automorphic.Sobolev
