-- Prove2me | Theorems.hex_37.hex_3b.Thm_HodgeComputer_CycleQ2_normalChart_degree_three_character_zero_monomials
-- name    : HodgeComputer.CycleQ2.normalChart_degree_three_character_zero_monomials
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-01T19:39:29.710566+00:00
-- url     : https://prove2.me/theorems/373b85ba-87ce-52b4-8196-61e5f9e98964
-- statement:
--   **The degree-three sixth-root-character-zero monomials are exactly ten: the search space of
--   the parent `HodgeComputer.CycleQ2.normalChart_character_zero_degree_three` is a
--   10-dimensional affine space.**
--
--   Let $F$ be the cyclic sextic of the cyclic-coupling instance, let
--   $w=(2,1,0,3,2,1)$ be the sixth-root weights of $(X_0,\dots,X_5)$, and write
--   $\operatorname{char}(\varphi)$ for the sixth-root character of a polynomial: a monomial
--   $X^d$ has character $\sum_i w_i d_i \bmod 6$, and a polynomial has character $\chi$ when
--   all of its monomials do.
--
--   The parent asks for a denominator $S$ that is
--   $$S\neq 0,\qquad S \text{ homogeneous of degree }3,\qquad \gcd(F,S)=1,$$
--   together with numerators $W_0,\dots,W_4$ and a quotient $Q$ satisfying
--   $$\mathrm{gradedLinear}\,S\,W\,Q=\mathrm{gradedInhomogeneous}\,S .$$
--   The two conditions on $S$ say exactly that **every monomial of $S$ has total degree $3$ and
--   sixth-root weight $0 \bmod 6$**.  The theorem below identifies those monomials:
--   $$X_0^3,\quad X_0^2X_4,\quad X_0X_1X_3,\quad X_0X_3X_5,\quad X_0X_4^2,\quad X_1X_3X_4,\quad X_2^3,\quad X_2X_3^2,\quad X_3X_4X_5,\quad X_4^3 .$$
--   Indeed, the weight of a degree-three monomial lies in $\{0,\dots,9\}$, so weight $0\bmod 6$
--   means weight $0$ or $6$; the weight-$0$ monomial is $X_2^3$, and the weight-$6$ ones are the
--   other nine.
--
--   **Consequences.**
--
--   1. Every admissible denominator of the parent is of the form
--      $$S=\sum_{i=0}^{9} c_i m_i,\qquad c\in\mathbb C^{10},$$
--      with $m_0,\dots,m_9$ the ten monomials above.  The parent's search space is therefore an
--   affine $10$-space, and the coefficients $c$ are the right coordinates: this is the
--   parameterisation used by the finite-field certificates of this cluster
--   (`cq2_parent_sweep.py`), where for fixed $c$ the parent's equation is the *linear* system
--   $M(c)u=b(c)$ with $2516$ columns.
--   2. The ten monomials are pairwise distinct, so the ten-dimensional parameterisation is
--      injective: a certificate at a given $c$ says something about exactly one denominator.
--   3. The remaining condition on $S$, the coprimality $\gcd(F,S)=1$, is *not* automatic: it
--      is a separate condition, and it is known to hold for $S=X_2^3$
--      (`HodgeComputer.CycleQ2.normalChart_X2_cubed_relPrime`).
--
--   **Proof.** The sixth-root weight of a degree-three exponent vector is
--   $$2d_0+d_1+3d_3+2d_4+d_5 \in \{0,1,\dots,9\},$$
--   so weight $0\bmod 6$ forces weight $0$ or weight $6$.  The proof splits on these two
--   cases and then, in the weight-$6$ case, on $d_3\in\{0,1,2,3\}$, on $d_0$ and on $d_1$;
--   every branch is closed by `omega` (the ten vectors are read off the resulting component
--   equations).  The proof file is `Sol_Stratum.lean`.
-- source:
--   Lean 4 proof of the stratum leaf of HodgeComputer.CycleQ2.normalChart_character_zero_degree_three (Prove2Me 127a2775-eb46-4bc2-ba17-a4373cc73077), elaborated against the platform's own Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474. The proof file is Sol_Stratum.lean; the finite combinatorial check is an omega-driven case analysis on the sixth-root weight.

import Definitions.hex_ae.hex_65.Def_HodgeComputerCycleQ2
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart
import Definitions.hex_06.hex_fd.Def_HodgeComputerCycleQ2SparseSource
import Definitions.hex_52.hex_04.Def_HodgeComputerCycleQ2ChartDivergence
import Definitions.hex_84.hex_5c.Def_HodgeComputerCycleQ2GradedLinear
import Definitions.hex_b2.hex_73.Def_HodgeComputerCycleQ2Character
import Definitions.hex_b1.hex_49.Def_HodgeComputerCycleQ2NumeratorCharacter

set_option autoImplicit false
open HodgeComputer HodgeComputer.CycleQ2

theorem HodgeComputer.CycleQ2.normalChart_degree_three_character_zero_monomials :
    ∀ (d : Fin 6 →₀ ℕ), d.degree = 3 →
      (↑(Finsupp.weight (R := ℕ) sixthRootWeight d) : ZMod 6) = 0 →
      (d = Finsupp.single 0 3 ∨
        d = Finsupp.single 0 2 + Finsupp.single 4 1 ∨
        d = Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 3 1 ∨
        d = Finsupp.single 0 1 + Finsupp.single 3 1 + Finsupp.single 5 1 ∨
        d = Finsupp.single 0 1 + Finsupp.single 4 2 ∨
        d = Finsupp.single 1 1 + Finsupp.single 3 1 + Finsupp.single 4 1 ∨
        d = Finsupp.single 2 3 ∨
        d = Finsupp.single 2 1 + Finsupp.single 3 2 ∨
        d = Finsupp.single 3 1 + Finsupp.single 4 1 + Finsupp.single 5 1 ∨
        d = Finsupp.single 4 3) := by
  sorry
