-- Prove2me | Theorems.hex_34.hex_06.Thm_BipartiteQS_KronSpectra_theorem_2_29
-- name    : BipartiteQS.KronSpectra.theorem_2_29
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T15:23:19.392459+00:00
-- url     : https://prove2.me/theorems/3406e8fc-5273-58e2-ad9f-c93557da86e6
-- title:
--   Theorem 2.29 (corrected: the strict inclusion needs $mn\ge2$) — $\mathrm{Kron}\subsetneq\mathrm{CLS}=\overline{\mathrm{CLS}}=\overline{\mathrm{Kron}}$
-- statement:
--   Fix $m,n$ and work in $\mathbb R^m\times\mathbb R^n\times\mathbb R^{mn}$. Let $\mathrm{CLS}$ be the set of admissible spectral triples $(r^A,r^B,r^{AB})$ of $\mathbb C^m\otimes\mathbb C^n$, and $\mathrm{Kron}$ the set of normalised triples $(\bar\mu,\bar\nu,\bar\lambda)$, $\mu\vdash(k,m)$, $\nu\vdash(k,n)$, $\lambda\vdash(k,mn)$, $k\ge1$, with $g_{\mu\nu\lambda}\neq0$. Then
--   $$\mathrm{Kron}\subseteq\mathrm{CLS}=\overline{\mathrm{CLS}}=\overline{\mathrm{Kron}},$$
--   where the overline denotes the closure, and if $mn\ge2$ the inclusion is strict: $\mathrm{Kron}\subsetneq\mathrm{CLS}$.
--
--   Differences from the source:
--   - correction: Kron ⊊ CLS for every H_A ⊗ H_B = ℂ^m ⊗ ℂ^n → Kron ⊆ CLS for all m, n, and Kron ≠ CLS whenever m n ≥ 2; reason: for m = n = 1 the only state is ρ = 1, so CLS = {((1),(1),(1))} = Kron (g_{(k),(k),(k)} = 1 for the trivial representations), and for m = 0 or n = 0 both sets are empty; the thesis's argument for strictness (p. 72, PDF 99) is an admissible irrational triple, which exists exactly when mn ≥ 2 (e.g. ρ_AB with spectrum (1/√2, 1 − 1/√2, 0, …)); the inclusion and both closure equalities are kept for all m, n
--   - encoding: Kron = the normalised triples (µ̄, ν̄, λ̄) with g_{µνλ} ≠ 0; triples in ℝ^{m+n+mn} → µ ⊢ (k, m), ν ⊢ (k, n), λ ⊢ (k, mn) with k ≥ 1; triples in ℝ^m × ℝ^n × ℝ^{mn} with the product topology; reason: the normalisation λ/k is undefined at k = 0; frames with more rows than the dimension give no vectors in ℝ^m, ℝ^n, ℝ^{mn}; the product topology is the Euclidean topology of ℝ^{m+n+mn}; same instances
--   - encoding: CLS = closure(CLS) = closure(Kron) → CLS = closure CLS ∧ closure CLS = closure Kron; reason: a chain of equalities written as two equations; same statement
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Theorem 2.29, p. 72

import Mathlib
import Definitions.hex_61.hex_02.Def_BipartiteQS_KronSpectra_Basic

namespace BipartiteQS.KronSpectra

/-- Theorem 2.29, p. 72 (corrected: the strict inclusion needs `mn ≥ 2`): for `ℂ^m ⊗ ℂ^n`,
`Kron ⊆ CLS`, and `Kron ≠ CLS` whenever `m n ≥ 2` (so `Kron ⊊ CLS`); moreover
`CLS = closure CLS = closure Kron` in `ℝ^m × ℝ^n × ℝ^{mn}`. -/
theorem theorem_2_29 (m n : ℕ) :
    Kron m n ⊆ CLS m n ∧ (1 < m * n → Kron m n ≠ CLS m n) ∧
      CLS m n = closure (CLS m n) ∧ closure (CLS m n) = closure (Kron m n) := by sorry

end BipartiteQS.KronSpectra
