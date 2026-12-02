-- Prove2me | Theorems.hex_2d.hex_11.Thm_HodgeComputer_CycleQ2_normalChart_character_zero_degree_three_structured_impossible
-- name    : HodgeComputer.CycleQ2.normalChart_character_zero_degree_three_structured_impossible
-- status  : Open
-- author  : @pageman
-- created : 2026-12-01T19:08:16.437229+00:00
-- url     : https://prove2.me/theorems/2d117452-dcc3-5f8e-80d1-7957fa27e6cb
-- statement:
--   Let $F$ be the cyclic sextic, $\Delta$ the two-monomial source,
--   $\mathrm{gradedLinear}\,S\,W\,Q=\mathrm{chartDivergence}(S,W)-F^2Q$ and
--   $\mathrm{gradedInhomogeneous}\,S=-S^2\Delta$.  The parent
--   `HodgeComputer.CycleQ2.normalChart_character_zero_degree_three` asks for a triple $(S,W,Q)$ with
--
--   $$S\neq 0,\quad S \text{ homogeneous of degree }3,\quad \deg S=3,\quad \gcd(F,S)=1,$$
--   $$W_j \text{ homogeneous of degree }10,\quad \mathrm{char}(W_j)=5+w_{j+1},\quad Q \text{ homogeneous of degree }10,\quad \mathrm{char}(Q)=1,$$
--   $$\mathrm{gradedLinear}\,S\,W\,Q=\mathrm{gradedInhomogeneous}\,S .$$
--
--   Write $m_0,\dots,m_9$ for the ten degree-three sixth-root-character-zero monomials
--   $$X_0^3,\ X_0^2X_4,\ X_0X_1X_3,\ X_0X_3X_5,\ X_0X_4^2,\ X_1X_3X_4,\ X_2^3,\ X_2X_3^2,\ X_3X_4X_5,\ X_4^3 .$$
--   Every admissible denominator is $S=\sum_i c_i m_i$, so the parent's search space is the
--   affine $10$-space of coefficient vectors $c$.
--
--   This record refutes the parent's existential for fourteen **structured** denominators:
--   the symmetric sums $X_0^3+X_2^3+X_4^3$, $X_0^3+X_4^3$, $X_0^3+2X_4^3$,
--   $X_2^3+X_2X_3^2$, $X_3X_4X_5+X_4^3$, the pairs $X_0X_1X_3+X_1X_3X_4$ and
--   $X_0X_4^2+X_1X_3X_4$, the four- and five-term sums
--   $X_0^3+X_0X_4^2+X_2^3+X_4^3$, $X_0^3+X_0^2X_4+X_0X_4^2+X_2^3+X_4^3$,
--   $X_0^3+X_0X_1X_3+X_0X_3X_5+X_4^3$, $X_0^2X_4+X_0X_3X_5+X_4^3$, $X_0^3+2X_2^3+X_4^3$,
--   and the two five-term sums $m_0+\dots+m_4$ and $m_5+\dots+m_9$.
--
--   For a fixed $S$ the parent's equation is **linear** in $(W,Q)$, so the question
--   "do numerators exist for this $S$?" is a linear consistency question over $\mathbb Q$.
--   Reducing modulo $F^2$ (clearing denominators with $F_{\mathrm{int}}=2F$ and
--   $\mathrm{src}_{\mathrm{int}}=4\Delta$) gives a system $A_S\,u=b_S$ with $2516$ columns
--   ($\deg 10$ for the numerators, $\deg 13$ for the quotient).  Over $\mathbb F_{101}$,
--   $$r=\operatorname{rank}_{101} A_S = 2516 = \#\{\text{columns}\},\qquad b_S\notin \mathrm{im}(A_S),$$
--   so $\operatorname{rank}_{101}[A_S\mid b_S]=2517>2516=\operatorname{rank}_{\mathbb Q}A_S$:
--   **no rational numerators exist** for the denominators listed above.  Since
--   $\operatorname{rank}_{\mathbb Q}A_S\le 2516$ for every $S$, every listed point is
--   certified infeasible over $\mathbb Q$.
--
--   Sweep script: `cq2_parent_sweep.py` (mode `list`); log `cand_exact.log`.
-- source:
--   Complete certificate for fourteen STRUCTURED combinations of the degree-three character-zero monomials: none of them admits numerators. For each S the full reduced system (F_int = 2F, src_int = 4*Delta, reduction modulo F^2) has 2516 columns; over F_101, rank_Fp(A_S) = 2516 = number of columns and b_S = NF(S^2 * src_int) is not in im(A_S), so rank_Q[A_S|b_S] >= 2517 for every one of the fourteen. Witness rows: 2518, 2529, 2519, 2517, 3834, 3483, 6813, 3434, 3650, 3372, 2526, 2594, 2594, 2696. Sweep script: cq2_parent_sweep.py.

import Definitions.hex_ae.hex_65.Def_HodgeComputerCycleQ2
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart
import Definitions.hex_06.hex_fd.Def_HodgeComputerCycleQ2SparseSource
import Definitions.hex_52.hex_04.Def_HodgeComputerCycleQ2ChartDivergence
import Definitions.hex_84.hex_5c.Def_HodgeComputerCycleQ2GradedLinear
import Definitions.hex_b2.hex_73.Def_HodgeComputerCycleQ2Character
import Definitions.hex_b1.hex_49.Def_HodgeComputerCycleQ2NumeratorCharacter

set_option autoImplicit false
open HodgeComputer HodgeComputer.CycleQ2

theorem HodgeComputer.CycleQ2.normalChart_character_zero_degree_three_structured_impossible :
    ¬ ∃ (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n) (Q : AmbientPoly n),
      (S = (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ) ∨ S = (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ) ∨ S = (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ) ∨ S = (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + MvPolynomial.C (σ := Fin 6) (2 : ℂ) * (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ) ∨ S = (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ∨ S = (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) ∨ S = (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) ∨ S = (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) ∨ S = (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ∨ S = (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) ∨ S = (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) + (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ) ∨ S = (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ) ∨ S = (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ) + MvPolynomial.C (σ := Fin 6) (2 : ℂ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ) ∨ S = (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) + (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ)) ∧
      S ≠ 0 ∧ S.IsHomogeneous 3 ∧ S.totalDegree = 3 ∧
      IsRelPrime F S ∧
      (∀ j, (W j).IsHomogeneous (3 + 7)) ∧
      Q.IsHomogeneous (2 * 3 + 4) ∧
      IsCharacter 0 (S : AmbientPoly 5) ∧
      IsCharacter 1 (Q : AmbientPoly 5) ∧
      (∀ j, IsCharacter (numeratorCharacter j) (W j : AmbientPoly 5)) ∧
      gradedLinear S W Q = gradedInhomogeneous S := by
  sorry
