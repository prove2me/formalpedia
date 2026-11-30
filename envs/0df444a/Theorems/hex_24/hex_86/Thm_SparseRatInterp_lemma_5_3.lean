-- Prove2me | Theorems.hex_24.hex_86.Thm_SparseRatInterp_lemma_5_3
-- name    : SparseRatInterp.lemma_5_3
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-29T03:22:24.618329+00:00
-- url     : https://prove2.me/theorems/24861755-e6ec-50dc-aeb9-fb693c5bc170
-- title:
--   Lemma 5.3 — the multiplicity $v_\varphi(f)$ of a primitive divisor $\varphi$ of $\mathcal P(n,s,d)$ in a product of $\ell$ sparse polynomials, in time $\mathrm{poly}(n,(d^2)!,s^{d^3},\ell)$
-- statement:
--   There is a deterministic $\mathrm{poly}(n,(d^2)!,s^{d^3},\ell)$-time algorithm that, given blackbox access to a product $f$ of $\ell$ polynomials in $\mathcal P(n,s,d)$ and blackbox access to a primitive divisor $\varphi$ for $\mathcal P(n,s,d)$, returns $v_\varphi(f)$, the largest $k$ with $\varphi^k\mid f$. For some explicit $m=\mathrm{poly}(n,(d^2)!,s^{d^3})$, evaluations of $f$ on the image of $G_{(m)}$ suffice.
--
--   Moreover, if $\varphi$ is an irreducible polynomial in $\mathcal P(n,s,d)$, the algorithm also applies when $f$ is a product of $\ell$ polynomials in $\mathcal P_{\mathrm{Factors}}(n,s,d)$.
--
--   **Formalization Note** The algorithm is one program of the unit-cost algebraic RAM with blackbox queries (`BInstr`), chosen together with the constant $C$ before all other data; the same program serves both cases. Blackbox $0$ is $f$ and blackbox $1$ is $\varphi$; the inputs are $n,s,d,\ell$ and $v_\varphi(f)$ is returned in word cell $0$. The factors of $f$ are non-zero (primitive divisors are taken for the class of non-zero polynomials of $\mathcal P(n,s,d)$). There is a function $m(n,s,d)\le C(n+(d^2)!+s^{d^3}+2)^C$ such that every query to $f$ is made at a point of the image of `genE e n m`. The step bound is $C(n+(d^2)!+s^{d^3}+\ell+2)^C$, the field is infinite or larger than this bound, and no factorization call is made.
-- source:
--   A. Chuyoon, A. Shpilka, Factoring Products of Sparse Irreducibles of Bounded Individual Degree via Rational Interpolation, STOC 2027 submission #569 (manuscript sha256 c9be1048…a1d; first version ECCC TR26-108), Definition 5.2 and Lemma 5.3, p. 17 ([CS26b, Definition 4.1, Lemma 4.13])

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_76.hex_78.Def_SparseLowFactors_BoundedDeg_Machine
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes
import Definitions.hex_29.hex_1f.Def_SparseRatInterp_Generator
import Definitions.hex_3f.hex_fb.Def_SparseRatInterp_Machine

open MvPolynomial SparseLowFactors.BoundedDeg

namespace SparseRatInterp

theorem lemma_5_3 :
    ∃ C : ℕ, ∃ P : List BInstr, ∃ mf : ℕ → ℕ → ℕ → ℕ,
    (∀ n s d : ℕ, mf n s d ≤ C * (n + (d ^ 2).factorial + s ^ (d ^ 3) + 2) ^ C) ∧
    ∀ (K : Type) [Field K] (n s d ℓ : ℕ),
      (Infinite K ∨ C * (n + (d ^ 2).factorial + s ^ (d ^ 3) + ℓ + 2) ^ C < Nat.card K) →
      ∀ w : ℕ, C * Nat.log 2 (n + (d ^ 2).factorial + s ^ (d ^ 3) + ℓ + 2) ≤ w →
      ∀ (fac : FactorOracle K) (e : ℕ → K), EnumOK e →
      ∀ (p : Fin ℓ → MvPolynomial (Fin n) K) (φ : MvPolynomial (Fin n) K),
        (((∀ r, p r ∈ classP s d) ∧ IsPrimitiveDivisor (classP s d) φ) ∨
          ((∀ r, InPF s d (p r)) ∧ Irreducible φ ∧ InP s d φ)) →
      ∃ (T : ℕ) (res : BResult K w),
        brun P fac e (polyBox ![∏ r, p r, φ]) T
          (loadWords w [(n : ℤ), (s : ℤ), (d : ℤ), (ℓ : ℤ)]) (loadFields ([] : List K)) =
            some res ∧
        T ≤ C * (n + (d ^ 2).factorial + s ^ (d ^ 3) + ℓ + 2) ^ C ∧
        res.facCalls = 0 ∧
        φ ^ (res.wm 0).toNat ∣ ∏ r, p r ∧
        ¬ φ ^ ((res.wm 0).toNat + 1) ∣ ∏ r, p r ∧
        ∀ qp ∈ res.queries, qp.1 = 0 →
          ∃ ξ : Fin 6 → K, ∀ k : Fin n,
            qp.2 k = MvPolynomial.eval ξ (genE e n (mf n s d) k) := by sorry

end SparseRatInterp
