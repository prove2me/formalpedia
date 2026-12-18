-- Prove2me | Theorems.hex_3a.hex_e7.Thm_ShortPathDequant_theorem_C_3
-- name    : ShortPathDequant.theorem_C_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:22:06.858071+00:00
-- url     : https://prove2.me/theorems/3ae7ffe3-c780-5a6b-9e24-3e059dc6688b
-- title:
--   Unknown optimum in the parameter-derived regime: success $\ge9/10$
-- statement:
--   Fix a rational $\eta\in(0,1)$. Even if $H_{\min}$ is unknown, there is a randomized algorithm that, for every weighted MAX-$k$-CSP instance, outputs an optimum assignment within time
--   $$2^{(1-c^\star_\eta)n+o(n)},\qquad c^\star_\eta=c_\eta(H_{\min}),$$
--   with probability at least $9/10$. The exponent $c^\star_\eta$ equals the exponent $c$ of Theorem 4.5. The algorithm runs $\mathrm{SearchBounded}(U_r,1/10)$ on fresh samples for $r=R_\eta,\dots,1$, where $U_r=-r/B_\eta$, and halts at the first non-NULL output. If every stage returns NULL, it falls back to exhaustive search over $\{-1,1\}^n$. The $o(n)$ term depends only on $k$ and $\eta$.
--
--   The main result therefore holds without the known-optimum assumption.
--
--   Differences from the source:
--   - encoding: there is a randomized algorithm (H_min unknown) → the loop of Theorem C.1 over U_r = −r/B_η with SearchBounded(U_r, 1/10) on fresh samples and the exhaustive fallback of the proof, with its step count; reason: the proof's algorithm is the witness; the fallback is the proof's r* = 0 case and the failure branch
--   - encoding: every weighted MAX-k-CSP instance → instances with m ≥ 1 constraints; reason: Σ, D, Λ_max and θ_η are undefined (0/0, empty maximum) when m = 0; the condition only excludes these undefined cases
--   - encoding: o(n) / for all sufficiently large n → a function f with f(n)/n → 0 chosen before n and the instance, with the bound stated for every n (no threshold n₀) (depending only on k and η); reason: the standard reading of the asymptotic notation; an instance-dependent o(n) would be meaningless
-- source:
--   Le Gall and Tamaki, Dequantizing Short-Path Quantum Algorithms, arXiv:2604.12131v1, Theorem C.3, p. 39 (PDF 41)

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework
import Definitions.hex_03.hex_d0.Def_ShortPathDequant_CSP

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace ShortPathDequant

/-- **Theorem C.3** (Removing the known-optimum assumption in the parameter-derived `(γ, η)`
regime), arXiv:2604.12131v1, p. 39 (PDF 41).

Fix `k` and a rational `η ∈ (0, 1)`. There is `f = o(n)` such that for every weighted MAX-k-CSP
instance with `m ≥ 1` constraints on `n` variables, the algorithm `loopOutput`/`loopSteps` (which
does not read `H_min`: it runs `SearchBounded(U_r, 1/10)` for `r = R_η, …, 1` on fresh samples,
`U_r = −r/B_η`, and falls back to exhaustive search over `{−1, 1}^n` when every stage returns
`NULL`) outputs an optimum assignment within `2^{(1 − c⋆_η)n + f(n)}` steps with probability at
least `9/10`, where `c⋆_η = c_η(H_min)`. -/
theorem theorem_C_3 (k : ℕ) (η : ℚ) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ f : ℕ → ℝ, IsLittleON f ∧
      ∀ (n : ℕ) (I : WCSP n k), 0 < I.m →
        ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (Z : ℕ × ℕ → Ω → Cube n), IsUniformSource P Z →
          (9 / 10 : ℝ) ≤ P.real {ω |
            (∃ y, I.loopOutput η (1 / 10) (fun r i => Z (r, i) ω) = some y ∧
              I.H y = Hmin I.H) ∧
            (I.loopSteps η (1 / 10) (fun r i => Z (r, i) ω) : ℝ)
              ≤ 2 ^ ((1 - I.cU η (Hmin I.H)) * n + f n)} := by sorry

end ShortPathDequant
