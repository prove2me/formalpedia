-- Prove2me | solution 1 for ComplexityUnpred.Catalytic.corollary_4_7
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:28:08.978223+00:00
-- url     : https://prove2.me/submissions/122f6f31-896c-433c-992f-8c8c868d00ad

import Mathlib
import Definitions.hex_0c.hex_e2.Def_ComplexityUnpred_Catalytic_WeakExcess
import Theorems.hex_20.hex_81.Thm_ComplexityUnpred_Catalytic_lemma_2_5
import Theorems.hex_f9.hex_f6.Thm_ComplexityUnpred_Catalytic_lemma_4_6

section
namespace ComplexityUnpred.Catalytic

theorem chk_corollary_4_7 {n ℓ : ℕ} (G : HypercubeDigraph n ℓ) (hG : G.IsDeterministic)
    (S : Multiset (Fin n → Bool)) (hS : S ≠ 0)
    (hadv : advFam S G.predictors < 1 / 2 ^ (ℓ + 1)) :
    ∃ s ∈ S, G.inDeg s ≤ G.outDeg s := by
  obtain ⟨s, hs, hlt⟩ := ComplexityUnpred.Catalytic.lemma_2_5
    (fun p : (Fin ℓ → Bool) × Bool => (G.predictors p).succeeds) (1 / 2 ^ (ℓ + 1)) (by positivity) S hS hadv
  rw [ComplexityUnpred.Catalytic.lemma_4_6 G hG s] at hlt
  refine ⟨s, hs, ?_⟩
  have h1 : ((G.inDeg s : ℝ) - (G.outDeg s : ℝ)) / 2 ^ (ℓ + 1) < 1 / 2 ^ (ℓ + 1) := by linarith
  rw [div_lt_div_iff_of_pos_right (by positivity)] at h1
  have h2 : (G.inDeg s : ℝ) < G.outDeg s + 1 := by linarith
  have h3 : G.inDeg s < G.outDeg s + 1 := by exact_mod_cast h2
  omega

end ComplexityUnpred.Catalytic
end

theorem solution : type_of% @ComplexityUnpred.Catalytic.chk_corollary_4_7 := @ComplexityUnpred.Catalytic.chk_corollary_4_7
