-- Prove2me | Theorems.hex_11.hex_d0.Thm_Young_Hybrid_lemma54
-- name    : Young.Hybrid.lemma54
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:46.401614+00:00
-- url     : https://prove2.me/theorems/11d061f5-94fd-5d3e-8956-cdf079a2ba99
-- title:
--   Young's Lemma 5.4
-- statement:
--   **Young's Lemma 5.4.** If $\Delta _\Theta (Q, k, T, M) \le  D$ then $S_\gamma  \le  (D/2) \sum _{(a,b)} \tau (ab) (|\gamma ⁽¹⁾_{a,b}|^2 + |\gamma ⁽^2⁾_{a,b}|^2)$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Lemma54`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Lemma54.lean#L194-L235

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open Young
open Young.Hybrid
variable {Θ : ThetaSel}

theorem Young.Hybrid.lemma54 {Q T M D : ℝ} {k : ℕ} (h : YoungBound Θ Q k T M D)
    (γ₁ γ₂ : ℕ × ℕ → ℂ) :
    bilinSum Θ Q k T M γ₁ γ₂ ≤
      D / 2 * ∑ x ∈ pairs M, (#(x.1 * x.2).divisors : ℝ) * (‖γ₁ x‖ ^ 2 + ‖γ₂ x‖ ^ 2) := by sorry
