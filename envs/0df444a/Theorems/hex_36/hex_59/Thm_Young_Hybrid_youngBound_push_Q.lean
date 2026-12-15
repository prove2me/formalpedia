-- Prove2me | Theorems.hex_36.hex_59.Thm_Young_Hybrid_youngBound_push_Q
-- name    : Young.Hybrid.youngBound_push_Q
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:07.115579+00:00
-- url     : https://prove2.me/theorems/365966eb-e908-56e1-b8d4-0a7730832bfb
-- title:
--   Pushing Q up in Young's bound
-- statement:
--   **Pushing $Q$ up** by a factor $Y \le  X⁴$, $X = QkTN$, at the cost of a constant and of a window of size $K (X⁴)^\eta $.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Push`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Push.lean#L134-L172

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset Real
open Young
open Young.Hybrid
variable {Θ : ThetaSel}

theorem Young.Hybrid.youngBound_push_Q {η : ℝ} (hη : 0 < η) : ∃ K C₀ : ℝ, 0 < K ∧ 0 < C₀ ∧
    ∀ (Q T N : ℝ) (k : ℕ), 1 ≤ Q → 1 ≤ k → 1 ≤ T → 1 ≤ N → ∀ Y : ℝ, 1 ≤ Y →
      Y ≤ (Q * k * T * N) ^ 4 → ∀ D : ℝ, 0 ≤ D →
        (∀ Q', Q * Y ≤ Q' → Q' ≤ Q * Y * (K * ((Q * k * T * N) ^ 4) ^ η) → YoungBound Θ Q' k T N D) →
          YoungBound Θ Q k T N (C₀ * D) := by sorry
