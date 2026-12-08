-- Prove2me | Theorems.hex_40.hex_a6.Thm_HarrowThesis_UnitaryGates_lemma_1_1
-- name    : HarrowThesis.UnitaryGates.lemma_1_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:39:28.500532+00:00
-- url     : https://prove2.me/theorems/40a605c5-f635-5cea-ab2d-80daa71f01c8
-- title:
--   Lemma 1.1 (Fannes) — $|H(\rho)-H(\sigma)|\le\varepsilon\log d+\eta(\varepsilon)$ for $\|\rho-\sigma\|_1\le\varepsilon$
-- statement:
--   For any states $\rho,\sigma$ on a system of dimension $d$, if $\|\rho-\sigma\|_1\le\varepsilon$ (full trace norm) then $|H(\rho)-H(\sigma)|\le\varepsilon\log d+\eta(\varepsilon)$, where $\eta(\varepsilon)=-\varepsilon\log\varepsilon$ if $\varepsilon\le1/e$ and $\eta(\varepsilon)=(\log e)/e$ otherwise; all logarithms base 2, $H$ the von Neumann entropy in bits.
--
--   Differences from the source:
--   - encoding: a system A of dimension d; states ρ^A, σ^A → a finite type X with d = card X; PSD trace-one matrices on X; reason: same instances
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Lemma 1.1, p. 25

import Mathlib
import Definitions.hex_08.hex_3a.Def_HarrowThesis_UnitaryGates_Entropy

open scoped Matrix ComplexOrder ComplexConjugate Kronecker

namespace HarrowThesis.UnitaryGates

/-- **Lemma 1.1 (Fannes)**, Harrow, arXiv:quant-ph/0512255v1, p. 25. For any states `ρ`, `σ` on a
system of dimension `d`, if `‖ρ − σ‖₁ ≤ ε` (full trace norm) then
`|H(ρ) − H(σ)| ≤ ε log d + η(ε)`, with `η(ε) = −ε log ε` for `ε ≤ 1/e` and `(log e)/e` otherwise
(logarithms base 2). -/
theorem lemma_1_1 {X : Type} [Fintype X] [DecidableEq X] (ρ σ : Matrix X X ℂ)
    (hρ : HarrowThesis.Resources.IsDensity ρ) (hσ : HarrowThesis.Resources.IsDensity σ) (ε : ℝ) (hε : HarrowThesis.Resources.traceNorm (ρ - σ) ≤ ε) :
    |vnEntropy ρ - vnEntropy σ| ≤ ε * Real.logb 2 (Fintype.card X) + fannesEta ε := by sorry

end HarrowThesis.UnitaryGates
