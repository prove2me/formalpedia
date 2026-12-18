-- Prove2me | Theorems.hex_09.hex_31.Thm_QMAQCMASpecForr_fact_11_5
-- name    : QMAQCMASpecForr.fact_11_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:46:57.874897+00:00
-- url     : https://prove2.me/theorems/09311d82-080f-5962-ab12-bfe53bccb7f7
-- title:
--   Fact 11.5 (p. 56): hopping operators and polynomials in γ^(S) preserve condensates
-- statement:
--   For all $r,k\ge0$ and $y_1,\dots,y_k$: $(\mathrm{id}-\mathrm{Con}_{r+2k})\tilde H_{y_k}\cdots\tilde H_{y_1}\mathrm{Con}_r=0$ (105); and for every polynomial $p$ in $2^n$ variables, with $M_p=\sum_Sp(\gamma^{(S)}_0,\dots,\gamma^{(S)}_{2^n-1})|\mathrm{tt}_S\rangle\langle\mathrm{tt}_S|$: $(\mathrm{id}-\mathrm{Con}_{r+2\deg p})M_p\mathrm{Con}_r=0$ (106).
--
--   Differences from the source:
--   - encoding: for all r >= 0 → r a natural number; reason: Con_r = Con_floor(r) and the bounds are increasing in r, so the real case follows
--   - encoding: polynomial p : R^{2^n} -> R and deg p → MvPolynomial indexed by {0,1}^n and its total degree; reason: the same objects
--   - encoding: l-boson space with the position Fock basis of (45) and momentum operators defined by (48) → C^{Fock n l} with coordinates the momentum Fock basis, momentum ladder operators acting as in (45), position operators by inverting (48); reason: Section 8.3: the momentum Fock basis is the exact analog of the position one; the Hadamard relation (48) holds in both descriptions, so the operators coincide
--   - encoding: sum over multisets S of size l → sum over l-tuples weighted by prod_x l_x!/l!; reason: a multiset with multiplicities l_x has exactly l!/prod_x l_x! orderings
-- source:
--   arXiv:2511.09551v2, Fact 11.5, p. 56

import Mathlib
import Definitions.hex_ba.hex_53.Def_QMAQCMASpecForr_Purify

set_option autoImplicit false

namespace QMAQCMASpecForr

open scoped BigOperators ComplexOrder
open Matrix Classical

/-- **Fact 11.5 (Hopping operators preserve condensates)** (arXiv:2511.09551v2, p. 56). For all
`r, k ≥ 0` and `y₁, …, y_k`, `(id − Con_{r+2k}) · H̃_{y_k} ⋯ H̃_{y₁} · Con_r = 0` (105); and for
every polynomial `p` in `2^n` variables, with `M_p = ∑_S p(γ^{(S)}_0, …, γ^{(S)}_{2^n−1})
|tt_S⟩⟨tt_S|`, `(id − Con_{r+2 deg p}) · M_p · Con_r = 0` (106). -/
theorem fact_11_5 (n ℓ : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (r k : ℕ) (y : Fin k → Cube n) :
    (1 - Con (ℓ := ℓ) ((r : ℝ) + 2 * k)) *
        ((List.finRange k).reverse.map fun i => Ht (ℓ := ℓ) (y i)).prod * Con (r : ℝ) = 0 ∧
      ∀ p : MvPolynomial (Cube n) ℝ,
        (1 - Con (ℓ := ℓ) ((r : ℝ) + 2 * p.totalDegree)) *
            diagPos (fun s => ((MvPolynomial.eval (fun y => gammaS s y) p : ℝ) : ℂ)) *
            Con (r : ℝ) = 0 := by sorry

end QMAQCMASpecForr
