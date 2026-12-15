-- Prove2me | Theorems.hex_15.hex_32.Thm_Young_Hybrid_famSum_mono
-- name    : Young.Hybrid.famSum_mono
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:00.403696+00:00
-- url     : https://prove2.me/theorems/153281d0-4850-5a1f-9cc7-6e9140603f5f
-- title:
--   Monotonicity of the family sum
-- statement:
--   If $f(q,\chi,\theta)\le g(q,\chi,\theta)$ for all $q,\chi,\theta$, then $\sum f\le\sum g$ over the family of moduli $q\in(Q/2,Q]$ coprime to $k$ and characters $\chi\bmod q$, $\theta\bmod k$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `HybridSieve`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/HybridSieve.lean#L34-L39

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Mathlib

open Finset ElliottHalberstam MeasureTheory
open Young
open Young.Hybrid
variable {Q k : ℕ}

theorem Young.Hybrid.famSum_mono {f g : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ}
    (h : ∀ q χ θ, f q χ θ ≤ g q χ θ) : famSum Q k f ≤ famSum Q k g := by sorry
