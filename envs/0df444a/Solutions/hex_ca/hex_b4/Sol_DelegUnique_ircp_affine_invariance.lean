-- Prove2me | solution 1 for DelegUnique.ircp_affine_invariance
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-18T15:08:23.214083+00:00
-- url     : https://prove2.me/submissions/455caea1-4d2b-4329-a48f-3c0b44f76c79

import Mathlib
import Definitions.hex_39.hex_1b.Def_DelegUnique_CCE
import Definitions.hex_b6.hex_34.Def_DelegUnique_IsEnforcementGame
namespace DelegUnique

/-- **IRCP is invariant under affine equivalence** (arXiv:2602.21470v1, Section 3, p. 13). If
`v_i = γ_i (u_i + β_i)` with `γ_i > 0` and constants `β_i`, then `IRCP(G) = IRCP(H)`. -/
theorem _root_.solution {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (u v : ι → (∀ i, A i) → ℝ) (h : AffEquiv u v) : IRCP u = IRCP v := by
  rcases h with ⟨γ, β, hγ, hv⟩
  have hexp : ∀ (μ : (∀ i, A i) → ℝ), IsDist μ → ∀ i,
      expU v μ i = γ i * (expU u μ i + β i) := by
    intro μ hμ i
    simp only [expU, hv]
    calc ∑ a, μ a * (γ i * (u i a + β i))
        = ∑ a, (γ i * (μ a * u i a) + γ i * β i * μ a) :=
          Finset.sum_congr rfl fun a _ => by ring
      _ = γ i * ∑ a, μ a * u i a + γ i * β i * ∑ a, μ a := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = γ i * (∑ a, μ a * u i a + β i) := by rw [hμ.2]; ring
  have hmix : ∀ (i : ι) (ν : A i → ℝ), IsDist ν → ∀ a,
      mixedAgainst v i ν a = γ i * (mixedAgainst u i ν a + β i) := by
    intro i ν hν a
    simp only [mixedAgainst, hv]
    calc ∑ b, ν b * (γ i * (u i (Function.update a i b) + β i))
        = ∑ b, (γ i * (ν b * u i (Function.update a i b)) + γ i * β i * ν b) :=
          Finset.sum_congr rfl fun b _ => by ring
      _ = γ i * ∑ b, ν b * u i (Function.update a i b) + γ i * β i * ∑ b, ν b := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = γ i * (∑ b, ν b * u i (Function.update a i b) + β i) := by rw [hν.2]; ring
  ext μ
  simp only [IRCP, Set.mem_setOf_eq]
  refine and_congr_right fun hμ => ?_
  constructor
  · intro h i ν c hc
    have hgi := hγ i
    have hcu : Guarantees u i ν (c / γ i - β i) := by
      refine ⟨hc.1, fun a => ?_⟩
      have ha := hc.2 a
      rw [hmix i ν hc.1 a] at ha
      have : c / γ i ≤ mixedAgainst u i ν a + β i := (div_le_iff₀ hgi).2 (by linarith)
      linarith
    have hle := h i ν (c / γ i - β i) hcu
    rw [hexp μ hμ i]
    have : c / γ i ≤ expU u μ i + β i := by linarith
    have := (div_le_iff₀ hgi).1 this
    linarith
  · intro h i ν c hc
    have hgi := hγ i
    have hcv : Guarantees v i ν (γ i * (c + β i)) := by
      refine ⟨hc.1, fun a => ?_⟩
      rw [hmix i ν hc.1 a]
      exact mul_le_mul_of_nonneg_left (by linarith [hc.2 a]) hgi.le
    have hle := h i ν (γ i * (c + β i)) hcv
    rw [hexp μ hμ i] at hle
    nlinarith

end DelegUnique

