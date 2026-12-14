-- Prove2me | Theorems.hex_3b.hex_f7.Thm_ZSZLPCodes_theorem_D_5
-- name    : ZSZLPCodes.theorem_D_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:24.539497+00:00
-- url     : https://prove2.me/theorems/3bf79281-c854-58fd-9ee5-2a15b4841f4c
-- title:
--   Theorem D.5 — symmetric five-block codes have Tanner 4-cycles, so $\mathrm{girth}(H_X)=\mathrm{girth}(H_Z)=4$
-- statement:
--   Let $G$ be a finite group and $a,b\in\mathbb F_2[G]$ trinomials with distinct monomial terms, and let $H_X,H_Z$ be defined by (1) with $A=L[a]$, $B=L[b]$, $C=R[a]$, $D=R[b]$. Then the Tanner graphs of $H_X$ and of $H_Z$ each contain a $4$-cycle; in particular
--   $$\mathrm{girth}(H_X)=4,\qquad\mathrm{girth}(H_Z)=4.$$
--
--   Differences from the source:
--   - encoding: 4-cycle; girth; trinomial → a closed walk of length 4 with Walk.IsCycle; egirth of the Tanner graph; wt = 3; reason: Lean convention; same instances
-- source:
--   Yifan Hong, Quantum LDPC codes with design rate 1/5 and good performance below 1000 physical qubits, arXiv:2607.27644v1, Theorem D.5, pp. 63–64

import Mathlib
import Definitions.hex_21.hex_25.Def_ZSZLPCodes_GroupAlgebra
import Definitions.hex_2c.hex_1d.Def_ZSZLPCodes_LPCode
import Definitions.hex_a3.hex_ec.Def_ZSZLPCodes_TannerGraph

namespace ZSZLPCodes

/-- Theorem D.5 (arXiv:2607.27644v1, p. 63): for a finite group `G` and trinomials `a, b` with
distinct monomial terms, the symmetric code (1) with `A = L[a], B = L[b], C = R[a], D = R[b]` has
4-cycles in the Tanner graphs of both `H_X` and `H_Z`; in particular
`girth(H_X) = girth(H_Z) = 4`. -/
theorem theorem_D_5 {G : Type*} [Group G] [Fintype G] (a b : GA G)
    (ha : IsTrinomial a) (hb : IsTrinomial b) :
    (∃ (u : (Fin 5 × G) ⊕ (Fin 2 × G)) (p : (tannerGraph (lpHX a b a b)).Walk u u),
        p.IsCycle ∧ p.length = 4) ∧
      (∃ (u : (Fin 5 × G) ⊕ (Fin 2 × G)) (p : (tannerGraph (lpHZ a b a b)).Walk u u),
        p.IsCycle ∧ p.length = 4) ∧
      girth (lpHX a b a b) = 4 ∧ girth (lpHZ a b a b) = 4 := by sorry

end ZSZLPCodes
