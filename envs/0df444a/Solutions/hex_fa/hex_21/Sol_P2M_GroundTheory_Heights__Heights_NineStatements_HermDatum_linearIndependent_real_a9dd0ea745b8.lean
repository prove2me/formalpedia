-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_linearIndependent_real_a9dd0ea745b8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T21:32:54.835801+00:00
-- url     : https://prove2.me/submissions/c7cc16a5-90a2-4814-b485-5a368b06e235

import Mathlib
import Definitions.hex_d6.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CocycleZeroMemInvariants
import Definitions.hex_85.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_LinearIndependentReal
import Theorems.hex_66.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_exists_emb_or_conj_294b76059b1d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
variable {Em : Type} [Field Em] [NumberField Em] [IsCMField Em] {Ψ : Type} [Fintype Ψ] {N j : ℕ}
namespace GroundTheory.Heights₂.Heights.NineStatements
namespace HermDatum
theorem _root_.solution (A : HermDatum Em Ψ N j) {m : ℕ} {x : Fin m → Fin N → Em}
    (hx : LinearIndependent ℚ x) :
    LinearIndependent ℝ fun k (p : Ψ × Fin N) => A.emb p.1 (x k p.2) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h1 : ∀ τ a, ∑ k, (c k : ℂ) * A.emb τ (x k a) = 0 := by
    intro τ a
    have := congr_fun hc (τ, a)
    simpa [Finset.sum_apply, Complex.real_smul] using this
  have h2 : ∀ (σ : Em →+* ℂ) a, ∑ k, (c k : ℂ) * σ (x k a) = 0 := by
    intro σ a
    obtain ⟨τ, h | h⟩ := A.exists_emb_or_conj σ
    · rw [← h]
      exact h1 τ a
    · rw [← h]
      have := congrArg (starRingEnd ℂ) (h1 τ a)
      simpa [map_sum, Complex.conj_ofReal] using this
  set ω := NumberField.integralBasis Em
  have hxω : ∀ (σ : Em →+* ℂ) (y : Em), σ y = ∑ i, ((ω.repr y i : ℚ) : ℂ) * σ (ω i) := by
    intro σ y
    conv_lhs => rw [← ω.sum_repr y]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_mul, eq_ratCast, map_ratCast]
  have h3 : ∀ a i, ∑ k, c k * (ω.repr (x k a) i : ℝ) = 0 := by
    intro a
    have key : ∀ (σ : Em →+* ℂ),
        ∑ i, ((∑ k, c k * (ω.repr (x k a) i : ℝ) : ℝ) : ℂ) * σ (ω i) = 0 := by
      intro σ
      rw [← h2 σ a]
      simp only [hxω σ (x _ a)]
      push_cast
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    have hli := (NumberField.mixedEmbedding.latticeBasis Em).linearIndependent
    rw [Fintype.linearIndependent_iff] at hli
    refine hli _ (Prod.ext (funext fun w => ?_) (funext fun w => ?_))
    · simp only [Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply,
        NumberField.mixedEmbedding.latticeBasis_apply,
        NumberField.mixedEmbedding.mixedEmbedding_apply_isReal, smul_eq_mul, Prod.fst_zero,
        Pi.zero_apply]
      apply Complex.ofReal_injective
      push_cast
      simp only [InfinitePlace.embedding_of_isReal_apply]
      have hk := key w.1.embedding
      push_cast at hk
      exact hk
    · simp only [Prod.snd_sum, Finset.sum_apply, Prod.smul_snd, Pi.smul_apply,
        NumberField.mixedEmbedding.latticeBasis_apply,
        NumberField.mixedEmbedding.mixedEmbedding_apply_isComplex, Complex.real_smul,
        Prod.snd_zero, Pi.zero_apply]
      exact key _
  intro k
  rw [← Module.forall_dual_apply_eq_zero_iff ℚ (c k)]
  intro φ
  have h4 : ∑ k, φ (c k) • x k = 0 := by
    funext a
    apply ω.repr.injective
    ext i
    have := congrArg φ (h3 a i)
    rw [map_sum, map_zero] at this
    simp only [Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, Finsupp.coe_finsetSum,
      Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply]
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm (c k), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  exact Fintype.linearIndependent_iff.1 hx _ h4 k
end HermDatum
end GroundTheory.Heights₂.Heights.NineStatements
