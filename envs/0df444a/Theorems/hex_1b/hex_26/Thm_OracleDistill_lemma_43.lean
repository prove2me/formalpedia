-- Prove2me | Theorems.hex_1b.hex_26.Thm_OracleDistill_lemma_43
-- name    : OracleDistill.lemma_43
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:55:51.781717+00:00
-- url     : https://prove2.me/theorems/1b26efc7-63f2-5928-a6fc-cd0d5fd9089e
-- title:
--   Lemma 43 — the set {γ : p < pth(γ,ν)} is open to the left
-- statement:
--   (Constant error rate stays below the threshold at a smaller overhead exponent; arXiv:2609.31596v1, Lemma 43, p. 92). For any constant overhead exponent `γ₀ ∈ (0, 1)`, any decay rate `ν ∈ [0, ∞)`, and any constant error rate `p < p_th(γ₀, ν)`, there is a constant overhead exponent `γ ∈ (0, γ₀)` with `p < p_th(γ, ν)`. (`p ≥ 0`.)
--
--   Differences from the source: none.
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 43, p. 92

import Mathlib
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 43** (Constant error rate stays below the threshold at a smaller overhead exponent;
arXiv:2609.31596v1, Lemma 43, p. 92). For any constant overhead exponent `γ₀ ∈ (0, 1)`, any decay
rate `ν ∈ [0, ∞)`, and any constant error rate `p < p_th(γ₀, ν)`, there is a constant overhead
exponent `γ ∈ (0, γ₀)` with `p < p_th(γ, ν)`. (`p ≥ 0`.) -/
theorem lemma_43 (γ₀ : ℝ) (h0 : 0 < γ₀) (h1 : γ₀ < 1) (ν : ℝ) (hν : 0 ≤ ν) (p : ℝ) (hp0 : 0 ≤ p)
    (hp : p < pth γ₀ ν) : ∃ γ ∈ Set.Ioo 0 γ₀, p < pth γ ν := by sorry

end OracleDistill
