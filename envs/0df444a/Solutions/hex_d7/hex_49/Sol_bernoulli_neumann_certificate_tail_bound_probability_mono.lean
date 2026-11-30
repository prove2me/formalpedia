-- Prove2me | solution 1 for bernoulli_neumann_certificate_tail_bound_probability_mono
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-06-14T00:11:45.752329+00:00
-- url     : https://prove2.me/submissions/f30becd0-d1dd-48ea-9e7d-0fe8a3d1fb0a

import Theorems.hex_fd.hex_7a.Thm_bernoulli_event_probability_mono
import Theorems.hex_2e.hex_9c.Thm_neumann_certificate_tail_spectral_bound_mono
import Definitions.hex_a8.hex_5b.Def_matrix_completion_neumann

open MatrixCompletion


open MatrixCompletion

/-- Lift deterministic threshold monotonicity for the Neumann tail to Bernoulli
event-probability monotonicity. -/
theorem solution
    {n₁ n₂ r : ℕ} {M : Matrix (Fin n₁) (Fin n₂) ℝ} (S : SVD M r)
    (p : ℝ) (k0 : ℕ) (small large c β : ℝ) :
    0 ≤ p → p ≤ 1 →
    small ≤ large →
    bernoulliEventProb p
        (fun Omega => NeumannCertificateTailSpectralBound Omega S p k0 small) ≥
        1 - c * Real.rpow (↑(max n₁ n₂)) (-β) →
    bernoulliEventProb p
        (fun Omega => NeumannCertificateTailSpectralBound Omega S p k0 large) ≥
        1 - c * Real.rpow (↑(max n₁ n₂)) (-β) := by
  intro hpNonneg hpLeOne hSmallLarge hProb
  have hMono :
      bernoulliEventProb p
          (fun Omega => NeumannCertificateTailSpectralBound Omega S p k0 small) ≤
        bernoulliEventProb p
          (fun Omega => NeumannCertificateTailSpectralBound Omega S p k0 large) :=
    bernoulli_event_probability_mono p
      (fun Omega => NeumannCertificateTailSpectralBound Omega S p k0 small)
      (fun Omega => NeumannCertificateTailSpectralBound Omega S p k0 large)
      hpNonneg hpLeOne
      (by
        intro Omega hBound
        exact neumann_certificate_tail_spectral_bound_mono
          S Omega p k0 small large hSmallLarge hBound)
  exact le_trans hProb hMono
