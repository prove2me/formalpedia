-- Prove2me | Theorems.hex_1d.hex_c6.Thm_Young_Hybrid_pointwise_trivial
-- name    : Young.Hybrid.pointwise_trivial
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:09.517121+00:00
-- url     : https://prove2.me/theorems/1dc61fce-f605-5ccb-9685-0a5b7033a900
-- title:
--   Pointwise bound behind the trivial bound
-- statement:
--   Pointwise: $|\sum _{(a,b)} \alpha _{a,b} \lambda (a,b)|^2 \le  2H \sum _{b \le  B} b |\sum _{a \le  N/b} \beta _b(a) \psi (a) a^{it}|^2 + 2H \sum _{a \le  B} a |\sum _{b \le  N/a} \gamma _a(b) \psi (b) b^{it}|^2$, $B = \lfloor \sqrtN\rfloor $, $H = \sum _{b \le  B} 1/b$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Trivial`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Trivial.lean#L190-L238

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset MeasureTheory
open Young
open Young.Hybrid
variable {Q k : ℕ}
open scoped Classical

theorem Young.Hybrid.pointwise_trivial {q : ℕ} (χ : DirichletCharacter ℂ q) (θ : DirichletCharacter ℂ k)
    (t N : ℝ) (α : ℕ × ℕ → ℂ) :
    ‖∑ p ∈ pairs N, α p * lam χ θ t p‖ ^ 2 ≤
      2 * (∑ b ∈ Icc 1 ⌊Real.sqrt N⌋₊, (1 / (b : ℝ))) * ∑ b ∈ Icc 1 ⌊Real.sqrt N⌋₊, (b : ℝ) *
          ‖∑ a ∈ Icc 1 ⌊N / b⌋₊, (if (a, b) ∈ pairsLo N then α (a, b) else 0) *
            χ a * θ a * eit t a‖ ^ 2 +
        2 * (∑ b ∈ Icc 1 ⌊Real.sqrt N⌋₊, (1 / (b : ℝ))) * ∑ a ∈ Icc 1 ⌊Real.sqrt N⌋₊, (a : ℝ) *
          ‖∑ b ∈ Icc 1 ⌊N / a⌋₊,
            (if (a, b) ∈ pairsHi N then (starRingEnd ℂ) (α (a, b)) else 0) *
              χ b * θ b * eit t b‖ ^ 2 := by sorry
