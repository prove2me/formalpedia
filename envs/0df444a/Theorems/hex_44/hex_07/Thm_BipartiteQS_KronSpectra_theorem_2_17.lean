-- Prove2me | Theorems.hex_44.hex_07.Thm_BipartiteQS_KronSpectra_theorem_2_17
-- name    : BipartiteQS.KronSpectra.theorem_2_17
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T15:23:19.628751+00:00
-- url     : https://prove2.me/theorems/44070777-e9b3-5b9f-aff7-7bc3a474f1a3
-- title:
--   Theorem 2.17 — a rational admissible triple has $g_{Mr^A,Mr^B,Mr^{AB}}\neq0$ for some integer $M>0$
-- statement:
--   Let $\rho_{AB}$ be a density operator on $\mathbb C^m\otimes\mathbb C^n$ with spectral triple $r^A=\operatorname{Spec}\rho_A\in\mathbb R^m$, $r^B=\operatorname{Spec}\rho_B\in\mathbb R^n$, $r^{AB}=\operatorname{Spec}\rho_{AB}\in\mathbb R^{mn}$ (nonincreasing order, $\rho_A=\operatorname{Tr}_B\rho_{AB}$, $\rho_B=\operatorname{Tr}_A\rho_{AB}$), and suppose every entry of $r^A$, $r^B$, $r^{AB}$ is rational. Then there is an integer $M>0$ such that $Mr^A$, $Mr^B$, $Mr^{AB}$ are Young frames (with $M$ boxes and at most $m$, $n$, $mn$ rows) and
--   $$g_{Mr^A,\,Mr^B,\,Mr^{AB}}\neq0.$$
--
--   Differences from the source:
--   - encoding: ρ_AB a density operator with rational spectral triple (r^A, r^B, r^AB) → hypotheses IsSpectrumOf (Tr_B ρ) r^A, IsSpectrumOf (Tr_A ρ) r^B, IsSpectrumOf (ρ read on Fin (mn)) r^AB, and every entry of r^A, r^B, r^AB is a rational number; reason: every density operator has exactly one sorted spectrum and IsSpectrumOf already says that the matrices are density operators; same instances
--   - encoding: an integer m > 0 with g_{m r^A, m r^B, m r^AB} ≠ 0 → an M > 0 and Young frames µ ⊢ (M, m), ν ⊢ (M, n), λ ⊢ (M, mn) whose i-th rows have M r^A_i, M r^B_i, M r^AB_i boxes, with kron µ ν λ ≠ 0; reason: g is defined on Young frames, so M r^A, M r^B, M r^AB must be frames; since the spectra are nonincreasing and sum to 1 these are frames with M boxes and at most m, n, mn rows; the scaling integer is named M to avoid a clash with the dimension m; same instances
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Theorem 2.17, p. 50

import Mathlib
import Definitions.hex_61.hex_02.Def_BipartiteQS_KronSpectra_Basic

namespace BipartiteQS.KronSpectra

open QAlgorithms QAlgorithms.Schur KWSpectrum.Estimator

/-- Theorem 2.17, p. 50: let `ρ_AB` be a density operator on `ℂ^m ⊗ ℂ^n` (indexed by
`Fin m × Fin n`) with spectral triple `r^A = Spec ρ_A`, `r^B = Spec ρ_B`,
`r^AB = Spec ρ_AB ∈ ℝ^{mn}` (the matrix read on `Fin (m n)`), all of whose entries are rational.
Then there is an integer `M > 0` (the thesis's `m`) such that `M r^A`, `M r^B`, `M r^AB` are Young
frames `µ ⊢ (M, m)`, `ν ⊢ (M, n)`, `λ ⊢ (M, mn)` (row `i` of `µ` has `M r^A_i` boxes, etc.) and
`g_{M r^A, M r^B, M r^AB} = g_{µνλ} ≠ 0`. -/
theorem theorem_2_17 {m n : ℕ} (ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ)
    (rA : Fin m → ℝ) (rB : Fin n → ℝ) (rAB : Fin (m * n) → ℝ)
    (hA : IsSpectrumOf (traceRight ρ) rA) (hB : IsSpectrumOf (traceLeft ρ) rB)
    (hAB : IsSpectrumOf (ρ.reindex finProdFinEquiv finProdFinEquiv) rAB)
    (hqA : ∀ i, ∃ q : ℚ, rA i = q) (hqB : ∀ i, ∃ q : ℚ, rB i = q)
    (hqAB : ∀ i, ∃ q : ℚ, rAB i = q) :
    ∃ (M : ℕ) (mu : Partition m M) (nu : Partition n M) (la : Partition (m * n) M),
      0 < M ∧
      (∀ i : Fin m, ((mu.val.rowLen i : ℕ) : ℝ) = M * rA i) ∧
      (∀ i : Fin n, ((nu.val.rowLen i : ℕ) : ℝ) = M * rB i) ∧
      (∀ i : Fin (m * n), ((la.val.rowLen i : ℕ) : ℝ) = M * rAB i) ∧
      BipartiteQS.SpectraKron.kron mu nu la ≠ 0 := by sorry

end BipartiteQS.KronSpectra
