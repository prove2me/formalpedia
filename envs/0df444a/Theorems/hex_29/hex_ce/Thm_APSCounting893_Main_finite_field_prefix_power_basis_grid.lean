-- Prove2me | Theorems.hex_29.hex_ce.Thm_APSCounting893_Main_finite_field_prefix_power_basis_grid
-- name    : APSCounting893.Main.finite_field_prefix_power_basis_grid
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T01:04:59.108155+00:00
-- url     : https://prove2.me/theorems/29cea403-4010-5fb3-bf22-ef3fc3fb092f
-- title:
--   An explicit prefix grid of distinct power-basis elements
-- statement:
--   Let $p$ be a prime and $f\in\mathbb F_p[z]$ monic of degree $b$. For any $M\le p^b$, the elements
--   $$
--   \gamma_a=\sum_{i=0}^{b-1}
--   \left(\left\lfloor\frac{a}{p^i}\right\rfloor\bmod p\right)\bar z^i,
--   \qquad 0\le a<M,
--   $$
--   are pairwise distinct in $\mathbb F_p[z]/(f)$, so their set has exactly $M$ elements. If $f$ is irreducible of positive degree, this is a grid in the actual presented finite field.
--
--   The construction uses explicit base-$p$ digits as power-basis coordinates. When $M$ is a power of two, a uniform binary index therefore gives a uniform element of this grid. This supplies a concrete sampling set for the sufficiently large extensions used in Remark 6.7. No primitive generator or multiplicative-order hypothesis is required.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, finite-field power-basis representation and sampling from a sufficiently large extension in Remark 6.7, printed p. 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf; Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Lemma 2.13 and its finite-field representation convention, https://arxiv.org/abs/2602.17904. The explicit prefix grid is the power-basis enumeration of the stated extension representation.

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.finite_field_prefix_power_basis_grid
    (p : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p)) (hf : f.Monic)
    (M : ℕ) (hM : M ≤ p^f.natDegree) :
    Function.Injective (fun a : Fin M =>
      ∑ i : Fin f.natDegree,
        ((a.val/p^i.val%p : ℕ) : AdjoinRoot f) * AdjoinRoot.root f ^ i.val) ∧
    (Finset.univ.image (fun a : Fin M =>
      ∑ i : Fin f.natDegree,
        ((a.val/p^i.val%p : ℕ) : AdjoinRoot f) * AdjoinRoot.root f ^ i.val)).card = M := by sorry
