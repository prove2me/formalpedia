-- Prove2me | Theorems.hex_29.hex_2b.Thm_SymBoolFunc_endpoint_test_nonzero
-- name    : SymBoolFunc.endpoint_test_nonzero
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:46:27.681122+00:00
-- url     : https://prove2.me/theorems/292b3001-0e77-57c5-bd35-f732b458f346
-- title:
--   The elementary endpoint test of Section 10.2 has nonzero moment
-- statement:
--   Let $q_0=129/130$ and $L=2000$, and let
--   $$\psi_{L,q_0}(j)=\sum_{a=0}^{L}(-1)^a\binom La q_0^{L-a}(1-q_0)^a\binom{j-1}a$$
--   be the geometric-tail polynomial of Section 9.2. For integers $t\ge0$ and $u_*\ge1$ put
--   $$\varphi_{t,u_*}(i)=\psi_{L,q_0}(t-i)\Bigl(1+\frac{t-i}{u_*}\Bigr)^{L+1}.$$
--   There is a constant $U_0>0$ such that the following holds. Let $N,t$ be integers with $2t<N$, put $u_*=N-2t$, and assume $u_*\ge U_0$ and $t/(N-t)\le q_0$. Let $(Z'_i)_{i\ge0}$ be complex numbers with $|Z'_i|\le2$ for $0\le i\le N$, $Z'_i=0$ for $t<i<N-t$, and $|Z'_t|=2$. Then
--   $$\sum_{i=0}^N(-1)^i\binom Ni\,\varphi_{t,u_*}(i)\,Z'_i\ne0 .$$
--
--   In the long-agreement case of Section 10.2 this is applied to the period difference $Z'_i=Z_{i+Q_0}-Z_i$ on the grid $0,\dots,N=n-Q_0$. Since $\varphi$ has fixed degree $2L+1$, below $r-Q_0$ for large $\Lambda$, the nonzero moment contradicts the vanishing moments of $Z'$.
--
--   **Formalization Note.** The paper takes any fixed $L$ with $q_0^{(L+2)/2}/(1-q_0)<1/16$; the formalization fixes $L=2000$. The binomial coefficient $\binom{j-1}a$ is the polynomial $(j-1)^{\underline a}/a!$ in $j$.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 10.2, 'An elementary endpoint test' in the long-agreement case. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/ElementaryEndpointTest.lean#L235-L399

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_d4.hex_9b.Def_SymBoolFunc_GeometricTails
import Definitions.hex_ae.hex_18.Def_SymBoolFunc_ElementaryEndpointTest

namespace SymBoolFunc

open Polynomial Finset

theorem endpoint_test_nonzero :
    ∃ U₀ : ℝ, 0 < U₀ ∧ ∀ (N t : ℕ) (Z' : ℕ → ℂ), 2 * t < N → U₀ ≤ ((N - 2 * t : ℕ) : ℝ) →
      (t : ℝ) / (N - t) ≤ qZero → (∀ i ≤ N, ‖Z' i‖ ≤ 2) →
      (∀ i, t < i → i < N - t → Z' i = 0) → ‖Z' t‖ = 2 →
      ∑ i ∈ range (N + 1), (-1 : ℂ) ^ i * (N.choose i : ℂ) *
        (endTestPoly t (N - 2 * t)).eval (i : ℂ) * Z' i ≠ 0 := by sorry

end SymBoolFunc
