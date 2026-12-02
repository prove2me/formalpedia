-- Prove2me | Theorems.hex_3f.hex_8b.Thm_HodgeComputer_CycleQ2_normalChart_character_zero_degree_three_monomials_impossible
-- name    : HodgeComputer.CycleQ2.normalChart_character_zero_degree_three_monomials_impossible
-- status  : Open
-- author  : @pageman
-- created : 2026-12-01T11:19:27.141294+00:00
-- url     : https://prove2.me/theorems/3f8b747a-4e5a-5ca9-a797-216be9834012
-- statement:
--   **No monomial denominator in the character-zero cubic stratum admits numerators.**
--
--   Let $F$ be the cyclic sextic
--   $$F=X_0^6+\tfrac12X_0^3X_1X_3X_4+\tfrac12X_0X_2^3X_3X_5+X_1^6+\tfrac12X_1^3X_2X_4X_5+X_2^6+X_3^6+X_4^6+X_5^6$$, let
--   $$\Delta=-9X_0^6X_1^2X_2^3X_3^2X_4^2X_5+\tfrac12X_0X_1^2X_2^6X_3^3X_4^2X_5^2$$ be the two-monomial source, and equip $\mathbb{C}[X_0,\dots,X_5]$ with the sixth-root weights $w=(2,1,0,3,2,1)$.
--
--   The degree-three monomials of character $0$ are exactly ten,
--   $$X_0^3,\ X_0^2X_4,\ X_0X_1X_3,\ X_0X_3X_5,\ X_0X_4^2,\ X_1X_3X_4,\ X_2^3,\ X_2X_3^2,\ X_3X_4X_5,\ X_4^3,$$
--   and the statement asserts that **not one** of them can serve as the denominator $S$: for each of the ten there are no numerators $W_0,\dots,W_4$ of degree $10$ in characters $\mathrm{numeratorCharacter}\,j$ and no quotient $Q$ of degree $10$ in character $1$ with
--   $$\mathrm{chartDivergence}(S,W)-F^2Q=-S^2\Delta .$$
--
--   **Ten certificates.** The equation is a single character-$1$ equation (partial differentiation removes one factor of the differentiated variable and therefore shifts the sixth-root character by $-w_i$, so every term of the $j$-th summand of $\mathrm{chartDivergence}$ has character $\mathrm{numeratorCharacter}\,j+2-w_{j+1}=1$), and its unknown space is the $2516$ degree-$10$ monomials $W\,j$ of character $\mathrm{numeratorCharacter}\,j$. Each monomial $S$ gives its own reduced system: with $F_{\mathrm{int}}=2F$ and $\mathrm{src}_{\mathrm{int}}=4\Delta$, reduction modulo $F^2$ (monic Gröbner divisor, leading monomial $X_0^{12}$) and clearing denominators gives an integer system $A_Su=b_S$ with $2516$ columns and between $7784$ and $12070$ rows depending on $S$.
--
--   For every one of the ten monomials, over $\mathbb F_{101}$,
--   $$\mathrm{rank}(A_S)=2516=\text{number of columns},\qquad b_S\notin\mathrm{im}(A_S),$$
--   so $\mathrm{rank}_{\mathbb Q}(A_S)=2516$ and $\mathrm{rank}_{\mathbb Q}[\,A_S\mid b_S\,]\ge 2517>2516$: **no rational numerators exist, for any of the ten monomials.**
--
--   **What this leaves open.** The general statement in which $S$ is an arbitrary degree-three character-zero polynomial (a linear combination of the ten monomials) is *not* settled by these certificates: the source term is quadratic in the coefficients of $S$, and the obstruction above was computed for the monomial points separately. Independently, the sum of the ten monomials and a generic coefficient vector also fail, so the feasible set, if non-empty, is a proper algebraic subset of the character-zero cubic stratum.
-- source:
--   Complete certificate for the MONOMIAL part of the character-zero cubic stratum: none of the ten degree-three character-zero monomials admits numerators. For each monomial S the full reduced system (F_int = 2F, src_int = 4*Delta, reduction modulo F^2) has 2516 columns and between 7784 and 12070 rows; over F_101, rank_Fp(A_S) = 2516 = number of columns and b_S = NF(S^2 * src_int) is not in im(A_S), so rank_Q(A_S) = 2516 and rank_Q[A_S|b_S] >= 2517 for every one of the ten. Sweep script: cq2_monomial_sweep.py.

import Definitions.hex_ae.hex_65.Def_HodgeComputerCycleQ2
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart
import Definitions.hex_06.hex_fd.Def_HodgeComputerCycleQ2SparseSource
import Definitions.hex_52.hex_04.Def_HodgeComputerCycleQ2ChartDivergence
import Definitions.hex_84.hex_5c.Def_HodgeComputerCycleQ2GradedLinear
import Definitions.hex_b2.hex_73.Def_HodgeComputerCycleQ2Character
import Definitions.hex_b1.hex_49.Def_HodgeComputerCycleQ2NumeratorCharacter

set_option autoImplicit false
open HodgeComputer HodgeComputer.CycleQ2

theorem HodgeComputer.CycleQ2.normalChart_character_zero_degree_three_monomials_impossible :
    ¬ ∃ (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n) (Q : AmbientPoly n),
      (S = (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (3 : ℕ) ∨ S = (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) ∨ S = (MvPolynomial.X (R := ℂ) (2 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ^ (2 : ℕ) ∨ S = (MvPolynomial.X (R := ℂ) (2 : Fin 6)) ^ (3 : ℕ) ∨ S = (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ∨ S = (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ^ (2 : ℕ) ∨ S = (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) * (MvPolynomial.X (R := ℂ) (5 : Fin 6)) ∨ S = (MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (1 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6)) ∨ S = (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (2 : ℕ) * (MvPolynomial.X (R := ℂ) (4 : Fin 6)) ∨ S = (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (3 : ℕ)) ∧
      S ≠ 0 ∧ S.IsHomogeneous 3 ∧ S.totalDegree = 3 ∧
      IsRelPrime F S ∧
      (∀ j, (W j).IsHomogeneous (3 + 7)) ∧
      Q.IsHomogeneous (2 * 3 + 4) ∧
      IsCharacter 0 (S : AmbientPoly 5) ∧
      IsCharacter 1 (Q : AmbientPoly 5) ∧
      (∀ j, IsCharacter (numeratorCharacter j) (W j : AmbientPoly 5)) ∧
      gradedLinear S W Q = gradedInhomogeneous S := by
  sorry
