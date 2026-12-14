-- Prove2me | solution 1 for CapacityPositivity.promised_classification
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-13T16:45:18.178452+00:00
-- url     : https://prove2.me/submissions/f0f29be0-908a-48b9-ae8a-e9554cd8accf

import Definitions.hex_24.hex_b5.Def_QPCTests
import Theorems.hex_9a.hex_0f.Thm_CapacityPositivity_results

open CapacityPositivity

theorem solution (r : ℚ) (hr : 0 ≤ r)
    (ℓ : Noncomputability.MatrixCode → ℕ) (hℓ : Cutoff ℓ) (ε : ℚ) (hε : 0 < ε) :
    JointReduction r (dichotomy ℓ r ε) ∧ Classification r (dichotomy ℓ r ε) := by
  obtain ⟨R, hR, ha⟩ := additive_factors r hr
  have h := shift_delay results.2.1 ha hR ℓ hℓ ε hε
  exact ⟨h, classification_of_joint hr h⟩
