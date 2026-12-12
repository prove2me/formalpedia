-- Prove2me | Theorems.hex_31.hex_de.Thm_SymBoolFunc_bounded_block_arithmetic
-- name    : SymBoolFunc.bounded_block_arithmetic
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:03.818551+00:00
-- url     : https://prove2.me/theorems/31de1352-84d7-53ae-96c6-a67df1c4918b
-- title:
--   Lemma 5.4 (Arithmetic of a bounded block)
-- statement:
--   Let $x_0,x_1,\dots$ be integers and let $P=z^d+p_{d-1}z^{d-1}+\dots+p_0\in\mathbb Q[z]$ be monic of degree $d\ge1$ with $p_0\ne0$. Let $N\ge 2d$ and suppose:
--   - $x_k\in\{-1,1\}$ for $0\le k<N$;
--   - the signs satisfy the recurrence of $P$: $x_{k+d}+p_{d-1}x_{k+d-1}+\dots+p_0x_k=0$ for $0\le k<N-d$;
--   - the Hankel matrix $\mathsf B_0=(x_{i+j})_{0\le i,j<d}$ is nonsingular.
--
--   Put $\sigma_0=N-2d+1\ge1$ and let $\mathcal M(P)=\prod_i\max(1,|\lambda_i|)$ be the Mahler measure of $P$, with roots $\lambda_i$ counted with multiplicity. Then
--   1. if $d^{d/2}<2^{\sigma_0}$, then $P$ has integer coefficients (there is a monic $Q\in\mathbb Z[z]$ whose image in $\mathbb Q[z]$ is $P$);
--   2. always
--   $$\log\mathcal M(P)\le\frac{d\log d}{\sigma_0}.$$
--
--   A long block of signs satisfying a regular rational recurrence forces the recurrence to be integral and its roots to be close to the unit circle on average. This yields the total-drift bound (Corollary 5.5) and, with Dobrowolski–Voutier, the cyclotomic structure under long agreement (Corollary 5.6).
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 5.3, Lemma 5.4 and equation (5.3). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/RecurrenceArithmetic.lean#L638-L698

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem bounded_block_arithmetic (x : ℕ → ℤ) (P : ℚ[X]) (hP : P.Monic)
    (hd : 1 ≤ P.natDegree) (_hreg : P.coeff 0 ≠ 0) {N : ℕ} (hN : 2 * P.natDegree ≤ N)
    (hx : ∀ k, k < N → x k = 1 ∨ x k = -1)
    (hrec : PolynomialRecurrenceOn (fun k ↦ (x k : ℚ)) P 0 N)
    (hdet : (hankel x 0 P.natDegree).det ≠ 0) :
    ((P.natDegree : ℝ) ^ ((P.natDegree : ℝ) / 2) < 2 ^ (N - 2 * P.natDegree + 1) →
      ∃ Q : ℤ[X], Q.Monic ∧ Q.map (Int.castRingHom ℚ) = P) ∧
    Real.log (P.map (algebraMap ℚ ℂ)).mahlerMeasure ≤
      P.natDegree * Real.log P.natDegree / (N - 2 * P.natDegree + 1 : ℕ) := by sorry

end SymBoolFunc
