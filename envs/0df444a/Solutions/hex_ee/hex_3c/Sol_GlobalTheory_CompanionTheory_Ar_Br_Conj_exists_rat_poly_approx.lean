-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Br.Conj.exists_rat_poly_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:24:48.64645+00:00
-- url     : https://prove2.me/submissions/196391cb-88f2-4bf6-b858-153adaf514bf

import Mathlib
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_09.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PadicEmbeddingsConjugateOfUnits
import Theorems.hex_2e.hex_f9.Thm_GlobalTheory_CompanionTheory_Ar_Br_Conj_norm_aeval_monomial_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Fl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Br GlobalTheory.CompanionTheory.Ar.Br.Conj
open UniformSpace Polynomial
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.CompanionTheory.Ar.Br.Conj
theorem _root_.solution (x y : PadicAlgCl p) (e : ℚ_[p][X]) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : ℚ[X], ‖aeval x u - aeval x e‖ < ε ∧ ‖aeval y u - aeval y e‖ < ε := by
  obtain ⟨N, hN⟩ : ∃ N, e.natDegree < N := ⟨_, Nat.lt_succ_self _⟩
  have hSx : 0 ≤ ∑ i ∈ Finset.range N, ‖x‖ ^ i := Finset.sum_nonneg fun i _ => by positivity
  have hSy : 0 ≤ ∑ i ∈ Finset.range N, ‖y‖ ^ i := Finset.sum_nonneg fun i _ => by positivity
  obtain ⟨δ, hδ0, hδx, hδy⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * ∑ i ∈ Finset.range N, ‖x‖ ^ i < ε ∧
      δ * ∑ i ∈ Finset.range N, ‖y‖ ^ i < ε := by
    have hD : 0 < ∑ i ∈ Finset.range N, ‖x‖ ^ i + ∑ i ∈ Finset.range N, ‖y‖ ^ i + 1 := by linarith
    refine ⟨ε / (∑ i ∈ Finset.range N, ‖x‖ ^ i + ∑ i ∈ Finset.range N, ‖y‖ ^ i + 1),
      div_pos hε hD, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, div_lt_iff₀ hD]
      nlinarith [mul_nonneg hε.le hSy]
    · rw [div_mul_eq_mul_div, div_lt_iff₀ hD]
      nlinarith [mul_nonneg hε.le hSx]
  have hr' : ∀ i, ∃ r : ℚ, ‖e.coeff i - (r : ℚ_[p])‖ < δ := fun i => Padic.rat_dense p (e.coeff i) hδ0
  choose r hr using hr'
  have key : ∀ z : PadicAlgCl p, ‖aeval z (∑ i ∈ Finset.range N, monomial i (r i)) - aeval z e‖ ≤
      δ * ∑ i ∈ Finset.range N, ‖z‖ ^ i := by
    intro z
    conv_lhs => rw [e.as_sum_range' N hN]
    rw [map_sum, map_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_aeval_monomial_sub, norm_sub_rev]
    exact mul_le_mul_of_nonneg_right (hr i).le (by positivity)
  exact ⟨_, (key x).trans_lt hδx, (key y).trans_lt hδy⟩
end GlobalTheory.CompanionTheory.Ar.Br.Conj
