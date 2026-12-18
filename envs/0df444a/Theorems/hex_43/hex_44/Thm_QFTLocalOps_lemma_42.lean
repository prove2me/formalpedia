-- Prove2me | Theorems.hex_43.hex_44.Thm_QFTLocalOps_lemma_42
-- name    : QFTLocalOps.lemma_42
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:35:29.580634+00:00
-- url     : https://prove2.me/theorems/4344625f-ae59-51f7-9b69-8e99452f9ed6
-- title:
--   Lemma 42 — a computable robustness radius around $C_{qa}$
-- statement:
--   There is a computable $R:\mathbb N\times\mathbb N\to\mathbb Q$ with positive values such that for every Bell scenario $(M,N)$, every $P\in C_{qa}$ and every $\mu\in[0,1]$, $P^\mu=(1-\mu)P+\mu P^I$ satisfies: every $\tilde P\in C_{ns}$ with $\|P^\mu-\tilde P\|\le\mu R(M,N)$ lies in $C_{qa}$ (158).
--
--   Differences from the source:
--   - encoding: a computable quantity R(M, N) ∈ ℚ₊ → a function R : ℕ → ℕ → ℚ with `Computable₂ R` and positive values; reason: computability of the quantity as a function of the scenario
-- source:
--   J. Mandrysch, R. Simmons, M. Navascués, Causality and realizability of local operations in quantum field theory, arXiv:2607.12976v2, p. 36, Lemma 42

import Mathlib
import Definitions.hex_c8.hex_8f.Def_QFTLocalOps_Bell

namespace QFTLocalOps

/-- arXiv:2607.12976v2, Lemma 42, p. 36. There is a computable function `R : ℕ → ℕ → ℚ` with
positive values such that for every Bell scenario `(M, N)`, every `P ∈ C_qa` and every
`μ ∈ [0, 1]`, the box `P^μ := (1 - μ) P + μ P^I` (with `P^I` the maximally mixed box (157))
satisfies: every `P̃ ∈ C_ns` with `‖P^μ - P̃‖ ≤ μ R(M, N)` lies in `C_qa` (eq. (158)). -/
theorem lemma_42 :
    ∃ R : ℕ → ℕ → ℚ, Computable₂ R ∧ ∀ M N : ℕ, 0 < R M N ∧
      ∀ P ∈ Cqa M N, ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
        ∀ Pt ∈ Cns M N,
          boxNorm ((1 - μ) • P + μ • mixedBox M N - Pt) ≤ μ * (R M N : ℝ) → Pt ∈ Cqa M N := by sorry

end QFTLocalOps
