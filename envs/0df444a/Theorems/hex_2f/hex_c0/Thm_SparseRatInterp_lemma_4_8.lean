-- Prove2me | Theorems.hex_2f.hex_c0.Thm_SparseRatInterp_lemma_4_8
-- name    : SparseRatInterp.lemma_4_8
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-28T15:09:07.122493+00:00
-- url     : https://prove2.me/theorems/2fc04659-1535-5e35-87aa-e000d52837a3
-- title:
--   Lemma 4.8 — in characteristic zero, an associate of $B$ from the rational functions $L_i$ in $\mathrm{poly}(n,m,\delta)$ operations
-- statement:
--   Suppose $F$ has characteristic zero. Let $b\in\mathcal P(n,s,d)$ be non-zero, $m,\Gamma$ as in (4), $B=b(\Gamma)$ and $\delta=(3m+n)nd$. Given the rational functions $L_i=(\partial_{x_i}b)(\Gamma)/B$, $1\le i\le n$, computed in Lemma 4.7 (as quotients of polynomials of degree at most $2\delta$), one can recover an associate polynomial $\lambda B$, $\lambda\ne0$, of $B(z)$ by solving a homogeneous linear system over $F$ of size $\mathrm{poly}(n,m,\delta)$.
--
--   **Formalization Note** The algorithm is one program of the unit-cost algebraic RAM with blackbox queries (`BInstr`), chosen together with the constant $C$ before all other data; $\Gamma$ is `ksGenE e n m`. The input is $n,s,d$ and, for $i=1,\dots,n$ in turn, the lists of terms of a numerator $U_i$ and a denominator $V_i\ne0$ of $L_i$ ($U_iB=V_i(\partial_{x_i}b)(\Gamma)$, degrees at most $2\delta$); $b$ itself is not given. The output $\lambda B$ is stored at the address in word cell $0$. The step bound is $C(n+m+\delta+2)^C$ and no factorization call is made. The characterization of the solution space of the linear system is the separate statement `lemma_4_8_system`.
-- source:
--   A. Chuyoon, A. Shpilka, Factoring Products of Sparse Irreducibles of Bounded Individual Degree via Rational Interpolation, STOC 2027 submission #569 (manuscript sha256 c9be1048…a1d; first version ECCC TR26-108), Lemma 4.8, p. 16

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_76.hex_78.Def_SparseLowFactors_BoundedDeg_Machine
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes
import Definitions.hex_29.hex_1f.Def_SparseRatInterp_Generator
import Definitions.hex_3f.hex_fb.Def_SparseRatInterp_Machine

open MvPolynomial SparseLowFactors.BoundedDeg

namespace SparseRatInterp

theorem lemma_4_8 :
    ∃ C : ℕ, ∃ P : List BInstr,
    ∀ (K : Type) [Field K] [CharZero K] (n s d : ℕ),
      ∀ w : ℕ, C * Nat.log 2 (n + paramM n s d + paramDelta n s d + 2) ≤ w →
      ∀ (fac : FactorOracle K) (e : ℕ → K), EnumOK e →
      ∀ b : MvPolynomial (Fin n) K, b ≠ 0 → InP s d b →
      ∀ U V : Fin n → MvPolynomial (Fin 4) K,
        (∀ i, V i ≠ 0 ∧
          U i * bind₁ (ksGenE e n (paramM n s d)) b =
            V i * bind₁ (ksGenE e n (paramM n s d)) (pderiv i b) ∧
          (U i).totalDegree ≤ 2 * paramDelta n s d ∧
          (V i).totalDegree ≤ 2 * paramDelta n s d) →
      ∀ tU tV : Fin n → List (K × (Fin 4 → ℕ)),
        (∀ i, IsSparseRep (U i) (tU i) ∧ IsSparseRep (V i) (tV i)) →
      ∃ (T : ℕ) (res : BResult K w),
        brun P fac e (fun _ _ => none) T
          (loadWords w ([(n : ℤ), (s : ℤ), (d : ℤ)] ++
            polysWords ((List.finRange n).flatMap fun i => [tU i, tV i])))
          (loadFields
            (polysFields ((List.finRange n).flatMap fun i => [tU i, tV i]) : List K)) =
            some res ∧
        T ≤ C * (n + paramM n s d + paramDelta n s d + 2) ^ C ∧
        res.facCalls = 0 ∧
        ∃ lam : K, lam ≠ 0 ∧
          decodePoly 4 res.wm res.fm (outPtr res.wm) =
            MvPolynomial.C lam * bind₁ (ksGenE e n (paramM n s d)) b := by sorry

end SparseRatInterp
