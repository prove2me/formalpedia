-- Prove2me | Theorems.hex_39.hex_db.Thm_SparseRatInterp_theorem_1_5
-- name    : SparseRatInterp.theorem_1_5
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:22:08.304489+00:00
-- url     : https://prove2.me/theorems/39db8f0e-f8a8-5b4f-9e79-6d9b83db8342
-- title:
--   Theorem 1.5 (main theorem) — deterministic factorization of a product of $\ell$ irreducible polynomials of $\mathcal P(n,s,d)$ from a blackbox in $\mathrm{poly}(n,(s\ell)^d)$ operations
-- statement:
--   Let $F$ be an arbitrary field. There is a deterministic algorithm which, given blackbox access to a product
--
--   $$
--   f=\prod_{i=1}^{\ell}h_i ,
--   $$
--
--   where $h_1,\dots,h_\ell\in\mathcal P(n,s,d)$ are (not necessarily distinct) irreducible polynomials, each a sum of at most $s$ monomials of individual degree at most $d$, returns (scalar multiples of) the $h_r$'s together with their multiplicities. The algorithm performs $\mathrm{poly}\bigl(n,(s\ell)^d\bigr)$ many field and bit operations.
--
--   For every constant $d$ this is a polynomial-time algorithm; it answers, in the bounded-individual-degree regime, the question of Dutta, Sinhababu and Thierauf on factoring products of sparse irreducible polynomials.
--
--   **Formalization Note** The algorithm is one program of the unit-cost algebraic RAM with blackbox queries (`BInstr`), chosen together with the constant $C$ before all other data; it works for all fields $F\subseteq K$, where $K$ is the computation field of Remark 1.4, infinite or with more than $C(n+d+(s\ell)^d+2)^C$ elements, the blackbox for $f$ is evaluated over $K$, and the univariate factorization oracle (any valid one) factors over $K$. The inputs are $n,s,d,\ell$. The output is a list of polynomials with coefficients in $F$, pairwise non-associate, each associate to some $h_r$ and every $h_r$ associate to one of them, stored at the address in word cell $0$; the multiplicity of each (the number of indices $r$ with $h_r$ associate to it) is stored in the word cells starting at the address in word cell $1$. The step bound is $C(n+d+(s\ell)^d+2)^C$, a `factor` call counting as one step, and every polynomial passed to `factor` has degree at most this bound; coefficient bit complexity is not counted (Remark 1.4, §6). The summand $d$ in the bound only matters when $s\ell\le1$.
-- source:
--   A. Chuyoon, A. Shpilka, Factoring Products of Sparse Irreducibles of Bounded Individual Degree via Rational Interpolation, STOC 2027 submission #569 (manuscript sha256 c9be1048…a1d; first version ECCC TR26-108), Theorem 1.5, p. 2 (proof §6, pp. 19–22)

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_76.hex_78.Def_SparseLowFactors_BoundedDeg_Machine
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes
import Definitions.hex_29.hex_1f.Def_SparseRatInterp_Generator
import Definitions.hex_3f.hex_fb.Def_SparseRatInterp_Machine

open MvPolynomial SparseLowFactors.BoundedDeg

namespace SparseRatInterp

theorem theorem_1_5 :
    ∃ C : ℕ, ∃ P : List BInstr,
    ∀ (F K : Type) [Field F] [Field K] [Algebra F K] (n s d ℓ : ℕ),
      (Infinite K ∨ C * (n + d + (s * ℓ) ^ d + 2) ^ C < Nat.card K) →
      ∀ w : ℕ, C * Nat.log 2 (n + d + (s * ℓ) ^ d + 2) ≤ w →
      ∀ fac : FactorOracle K, fac.Valid → ∀ e : ℕ → K, EnumOK e →
      ∀ h : Fin ℓ → MvPolynomial (Fin n) F, (∀ r, Irreducible (h r) ∧ InP s d (h r)) →
      ∃ (T : ℕ) (res : BResult K w),
        brun P fac e (polyBox fun _ : Fin 1 => map (algebraMap F K) (∏ r, h r)) T
          (loadWords w [(n : ℤ), (s : ℤ), (d : ℤ), (ℓ : ℤ)]) (loadFields ([] : List K)) =
            some res ∧
        T ≤ C * (n + d + (s * ℓ) ^ d + 2) ^ C ∧
        res.facMaxDeg ≤ C * (n + d + (s * ℓ) ^ d + 2) ^ C ∧
        ∃ G : List (MvPolynomial (Fin n) F),
          decodePolys n res.wm res.fm (outPtr res.wm) = G.map (map (algebraMap F K)) ∧
          (∀ g ∈ G, ∃ r, Associated g (h r)) ∧
          G.Pairwise (fun g g' => ¬ Associated g g') ∧
          (∀ r, ∃ g ∈ G, Associated g (h r)) ∧
          ∀ k : Fin G.length,
            (res.wm ((res.wm 1).toInt + (k : ℕ))).toNat =
              Nat.card {r : Fin ℓ // Associated (h r) (G.get k)} := by sorry

end SparseRatInterp
