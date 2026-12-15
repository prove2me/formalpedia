-- Prove2me | Theorems.hex_3a.hex_08.Thm_Young_Hybrid_lemma54_two
-- name    : Young.Hybrid.lemma54_two
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:22.329615+00:00
-- url     : https://prove2.me/theorems/3a089b1c-e9e7-586f-b2ed-674074fd1452
-- title:
--   Young's Lemma 5.4 with two sizes
-- statement:
--   **Lemma 5.4 with two sizes.**
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Lemma54Two`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Lemma54Two.lean#L146-L189

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_d9.hex_01.Def_Young_Hybrid_Lemma54Two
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

theorem Young.Hybrid.lemma54_two {Q T M₁ M₂ D₁ D₂ : ℝ} {k : ℕ} (h₁ : YoungBound Θ Q k T M₁ D₁)
    (h₂ : YoungBound Θ Q k T M₂ D₂) (γ₁ γ₂ : ℕ × ℕ → ℂ) :
    bilinSum2 Θ Q k T M₁ M₂ γ₁ γ₂ ≤
      D₁ / 2 * ∑ x ∈ pairs M₁, (#(x.1 * x.2).divisors : ℝ) * ‖γ₁ x‖ ^ 2 +
        D₂ / 2 * ∑ x ∈ pairs M₂, (#(x.1 * x.2).divisors : ℝ) * ‖γ₂ x‖ ^ 2 := by sorry
