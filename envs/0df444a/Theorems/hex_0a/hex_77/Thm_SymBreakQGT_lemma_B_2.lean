-- Prove2me | Theorems.hex_0a.hex_77.Thm_SymBreakQGT_lemma_B_2
-- name    : SymBreakQGT.lemma_B_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:01:26.773823+00:00
-- url     : https://prove2.me/theorems/0a779d59-97db-54b6-b752-cc0eec9ee5d9
-- title:
--   Lemma B.2 — commutator bound ‖[K, τ_{n,x}(H)]‖ ≤ c_η ‖[K, H]‖
-- statement:
--   **Lemma B.2** (arXiv:2609.11926v3, SM p. 11). Let `η` satisfy (B.1). For any Hermitian operator
--   `H`, any operator `K`, any positive integer `n` and any `x > 0`,
--   `‖[K, τ_{n,x}(H)]‖ ≤ c_η ‖[K, H]‖` (B.25) (operator norms, `c_η` of (B.5)).
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces H, H′ and states on them → ℂ^d, ℂ^{d′} for finite types d, d′; states are PSD trace-one matrices; reason: every finite-dimensional Hilbert space is unitarily ℂ^d
--   - encoding: τ_{n,x}(H) for Hermitian H, operator norm → functional calculus hermFun, opNorm; reason: literal
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Lemma B.2, SM p. 11 (PDF 21)

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic
import Definitions.hex_03.hex_d7.Def_SymBreakQGT_Cutoff

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Lemma B.2** (arXiv:2609.11926v3, SM p. 11). Let `η` satisfy (B.1). For any Hermitian operator
`H`, any operator `K`, any positive integer `n` and any `x > 0`,
`‖[K, τ_{n,x}(H)]‖ ≤ c_η ‖[K, H]‖` (B.25) (operator norms, `c_η` of (B.5)). -/
theorem lemma_B_2 {d : Type} [Fintype d] [DecidableEq d] (η : ℝ → ℝ) (R : ℝ) (hη : IsCutoff η R)
    (H K : Matrix d d ℂ) (hH : H.IsHermitian) (n : ℕ) (hn : 0 < n) (x : ℝ) (hx : 0 < x) :
    opNorm (K * hermFun (tauCut η n x) H - hermFun (tauCut η n x) H * K) ≤
      cEta η * opNorm (K * H - H * K) := by sorry

end SymBreakQGT
