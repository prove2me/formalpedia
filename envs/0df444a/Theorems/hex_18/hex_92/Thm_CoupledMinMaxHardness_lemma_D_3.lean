-- Prove2me | Theorems.hex_18.hex_92.Thm_CoupledMinMaxHardness_lemma_D_3
-- name    : CoupledMinMaxHardness.lemma_D_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:09:13.0577+00:00
-- url     : https://prove2.me/theorems/189214eb-6219-563a-ab19-5ec5db6aa604
-- title:
--   Lemma D.3 — the maximum of Lᵢ-Lipschitz functions is (maxᵢ Lᵢ)-Lipschitz
-- statement:
--   Let $n\ge1$ and let $h_i:\mathbb R^d\to\mathbb R$ be $L_i$-Lipschitz (Euclidean) for $i\in[n]$. Then $g=\max_{i\in[n]}h_i$ is $L$-Lipschitz with $L=\max_{i\in[n]}L_i$.
--
--   Differences from the source:
--   - encoding: i ∈ [n] → n ≥ 1; reason: a maximum over [n] presupposes n ≥ 1; n = 0 is undefined
-- source:
--   arXiv:2411.03248v3, Lemma D.3, p. 36

import Mathlib
import Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry

set_option autoImplicit false

namespace CoupledMinMaxHardness

/-- **Lemma D.3** (Bernasconi, Castiglioni, Celli and Farina, arXiv:2411.03248v3, Lemma D.3,
p. 36). "Let hᵢ : ℝ^d → ℝ be Lᵢ-Lipschitz functions for i ∈ [n]. Then g(·) = max_{i∈[n]} hᵢ(·) is
L-Lipschitz, where L = max_{i∈[n]} Lᵢ."

**Formalization Note** Lipschitz is for the Euclidean norm; `n ≥ 1` (the maximum over `[n]`). -/
theorem lemma_D_3 {d n : ℕ} [NeZero n] (h : Fin n → (Fin d → ℝ) → ℝ) (Lc : Fin n → ℝ)
    (hh : ∀ i, ∀ x y : Fin d → ℝ, |h i x - h i y| ≤ Lc i * nrm (x - y)) :
    ∀ x y : Fin d → ℝ,
      |Finset.univ.sup' Finset.univ_nonempty (fun i => h i x) -
          Finset.univ.sup' Finset.univ_nonempty (fun i => h i y)| ≤
        Finset.univ.sup' Finset.univ_nonempty Lc * nrm (x - y) := by sorry

end CoupledMinMaxHardness
