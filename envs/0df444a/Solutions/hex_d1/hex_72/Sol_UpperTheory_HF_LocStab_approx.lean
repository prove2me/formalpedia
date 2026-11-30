-- Prove2me | solution 1 for UpperTheory.HF.LocStab.approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:13:33.595204+00:00
-- url     : https://prove2.me/submissions/b02b8974-63a2-4385-aa59-68ee06a3fee8

import Mathlib
import Definitions.hex_36.hex_50.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_LocStab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Pointwise
open UpperTheory UpperTheory.HF UpperTheory.HF.LocStab
open Polynomial
variable {E : Type} [Field E] [NumberField E]
variable {l : ℕ} [Fact l.Prime]
namespace UpperTheory.HF.LocStab
theorem _root_.solution (β γ : PadicAlgCl l) (f : ℚ_[l][X]) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : ℚ[X], ‖aeval β G - aeval β f‖ < ε ∧ ‖aeval γ G - aeval γ f‖ < ε := by
  induction f using Polynomial.induction_on' generalizing ε with
  | add p q hp hq =>
    obtain ⟨G, h1, h2⟩ := hp (half_pos hε)
    obtain ⟨H, h3, h4⟩ := hq (half_pos hε)
    refine ⟨G + H, ?_, ?_⟩
    · simp only [map_add]
      rw [add_sub_add_comm]
      exact (norm_add_le _ _).trans_lt (by linarith)
    · simp only [map_add]
      rw [add_sub_add_comm]
      exact (norm_add_le _ _).trans_lt (by linarith)
  | monomial n a =>
    set M : ℝ := ‖β‖ ^ n + ‖γ‖ ^ n + 1 with hM
    have hMpos : 0 < M := by positivity
    obtain ⟨r, hr⟩ := Padic.rat_dense l a (div_pos hε hMpos)
    have key : ∀ δ : PadicAlgCl l, ‖δ‖ ^ n ≤ M → ‖aeval δ (monomial n r : ℚ[X]) - aeval δ (monomial n a : ℚ_[l][X])‖ < ε := by
      intro δ hδ
      have e1 : aeval δ (monomial n r : ℚ[X]) = algebraMap ℚ_[l] (PadicAlgCl l) (r : ℚ_[l]) * δ ^ n := by
        rw [aeval_monomial]
        simp
      have e2 : aeval δ (monomial n a : ℚ_[l][X]) = algebraMap ℚ_[l] (PadicAlgCl l) a * δ ^ n := by
        rw [aeval_monomial]
      rw [e1, e2, ← sub_mul, ← map_sub, norm_mul, norm_pow, PadicAlgCl.norm_extends, norm_sub_rev]
      calc ‖a - (r : ℚ_[l])‖ * ‖δ‖ ^ n ≤ ‖a - (r : ℚ_[l])‖ * M := by gcongr
        _ < ε / M * M := by gcongr
        _ = ε := by field_simp
    refine ⟨monomial n r, key β ?_, key γ ?_⟩
    · have := pow_nonneg (norm_nonneg γ) n
      linarith
    · have := pow_nonneg (norm_nonneg β) n
      linarith
end UpperTheory.HF.LocStab
