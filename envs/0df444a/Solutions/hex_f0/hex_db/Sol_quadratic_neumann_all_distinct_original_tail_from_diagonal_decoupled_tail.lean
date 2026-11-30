-- Prove2me | solution 1 for quadratic_neumann_all_distinct_original_tail_from_diagonal_decoupled_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-06-14T01:54:24.199913+00:00
-- url     : https://prove2.me/submissions/047d2689-6c1b-47d4-8f8c-f286a5c43c0c

import Theorems.hex_34.hex_ff.Thm_quadratic_neumann_all_distinct_diagonal_decoupled_equals_original
import Theorems.hex_fd.hex_7a.Thm_bernoulli_event_probability_mono
import Definitions.hex_a8.hex_5b.Def_matrix_completion_neumann

open MatrixCompletion


open MatrixCompletion

/-- Prove the original-tail transfer by monotonicity of Bernoulli probabilities
and the deterministic identity between the original all-distinct term and the
diagonal coupling of the triple-decoupled model. -/
theorem solution
    {n₁ n₂ r : Nat} {M : Matrix (Fin n₁) (Fin n₂) ℝ}
    (S : SVD M r) (p bound lower : ℝ) :
    0 ≤ p → p ≤ 1 →
    bernoulliEventProb p
        (fun Omega =>
          spectralNorm
            (quadraticNeumannAllDistinctDecoupledContribution
              Omega Omega Omega S p) ≤ bound) ≥ lower →
    bernoulliEventProb p
        (fun Omega =>
          spectralNorm (quadraticNeumannAllDistinctContribution Omega S p) ≤
            bound) ≥ lower := by
  intro hp0 hp1 hDiagProb
  have hMono :
      bernoulliEventProb p
          (fun Omega =>
            spectralNorm
              (quadraticNeumannAllDistinctDecoupledContribution
                Omega Omega Omega S p) ≤ bound) ≤
        bernoulliEventProb p
          (fun Omega =>
            spectralNorm (quadraticNeumannAllDistinctContribution Omega S p) ≤
              bound) :=
    bernoulli_event_probability_mono p
      (fun Omega =>
        spectralNorm
          (quadraticNeumannAllDistinctDecoupledContribution
            Omega Omega Omega S p) ≤ bound)
      (fun Omega =>
        spectralNorm (quadraticNeumannAllDistinctContribution Omega S p) ≤
          bound)
      hp0 hp1
      (by
        intro Omega hOmega
        simpa [quadratic_neumann_all_distinct_diagonal_decoupled_equals_original
          Omega S p] using hOmega)
  linarith
