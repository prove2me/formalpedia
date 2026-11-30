-- Prove2me | Theorems.hex_1b.hex_b4.Thm_SparseRatInterp_theorem_1_6
-- name    : SparseRatInterp.theorem_1_6
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-28T04:20:59.123255+00:00
-- url     : https://prove2.me/theorems/1bb45c0f-50de-45fe-ab71-45842bd2e04c
-- title:
--   Theorem 1.6 — bounded-individual-degree sparse rational interpolation: $\lambda a_1,\dots,\lambda a_N,\lambda b$ from blackboxes for $a_j/b$ in $\mathrm{poly}(n,s^d,N)$ operations
-- statement:
--   Let $F$ be an arbitrary field. Suppose we have blackbox access to rational functions
--
--   $$
--   \frac{a_j(x)}{b(x)},\qquad1\le j\le N,
--   $$
--
--   where $a_1,\dots,a_N,b\in\mathcal P(n,s,d)$, $b\ne0$ and $\gcd(a_1,\dots,a_N,b)=1$; the blackbox returns $\bot$ on zeros of $b$. Then there is a deterministic algorithm that performs $\mathrm{poly}(n,s^d,N)$ bit and field operations and recovers $\lambda a_1,\dots,\lambda a_N,\lambda b$ for some $\lambda\in F\setminus\{0\}$. In particular, the case $N=1$ solves the sparse rational interpolation problem for coprime sparse polynomials of bounded individual degree.
--
--   **Formalization Note** The algorithm is one program of the unit-cost algebraic RAM with blackbox queries (`BInstr`), chosen together with the constant $C$ before all other data; it works for all fields $F\subseteq K$, where $K$ is the computation field of Remark 1.4, infinite or with more than $C(n+N+d+s^d+2)^C$ elements, and the blackboxes are evaluated over $K$. The inputs are $n,s,d,N$; the output is the list $[\lambda b,\lambda a_1,\dots,\lambda a_N]$ with $\lambda\in F\setminus\{0\}$, stored at the address in word cell $0$. The step bound is $C(n+N+d+s^d+2)^C$: the paper's proof gives $\mathrm{poly}(n,N,d,s^d)$ and passes to $\mathrm{poly}(n,N,s^d)$ "since $s>1$"; for $s\ge2$ the two bounds are equivalent because $d\le s^d$. No factorization call is made.
-- source:
--   A. Chuyoon, A. Shpilka, Factoring Products of Sparse Irreducibles of Bounded Individual Degree via Rational Interpolation, STOC 2027 submission #569 (manuscript sha256 c9be1048…a1d; first version ECCC TR26-108), Theorem 1.6, pp. 2–3 (proof p. 15)

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_76.hex_78.Def_SparseLowFactors_BoundedDeg_Machine
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes
import Definitions.hex_29.hex_1f.Def_SparseRatInterp_Generator
import Definitions.hex_3f.hex_fb.Def_SparseRatInterp_Machine

open MvPolynomial SparseLowFactors.BoundedDeg

namespace SparseRatInterp

theorem theorem_1_6 :
    ∃ C : ℕ, ∃ P : List BInstr,
    ∀ (F K : Type) [Field F] [Field K] [Algebra F K] (n s d N : ℕ),
      (Infinite K ∨ C * (n + N + d + s ^ d + 2) ^ C < Nat.card K) →
      ∀ w : ℕ, C * Nat.log 2 (n + N + d + s ^ d + 2) ≤ w →
      ∀ (fac : FactorOracle K) (e : ℕ → K), EnumOK e →
      ∀ (a : Fin N → MvPolynomial (Fin n) F) (b : MvPolynomial (Fin n) F),
        b ≠ 0 → InP s d b → (∀ j, InP s d (a j)) → JointCoprime b a →
      ∃ (T : ℕ) (res : BResult K w),
        brun P fac e
          (fracBox (fun j => map (algebraMap F K) (a j)) (map (algebraMap F K) b)) T
          (loadWords w [(n : ℤ), (s : ℤ), (d : ℤ), (N : ℤ)]) (loadFields ([] : List K)) =
            some res ∧
        T ≤ C * (n + N + d + s ^ d + 2) ^ C ∧
        res.facCalls = 0 ∧
        ∃ lam : F, lam ≠ 0 ∧
          decodePolys n res.wm res.fm (outPtr res.wm) =
            map (algebraMap F K) (MvPolynomial.C lam * b) ::
              List.ofFn fun j => map (algebraMap F K) (MvPolynomial.C lam * a j) := by sorry

end SparseRatInterp
