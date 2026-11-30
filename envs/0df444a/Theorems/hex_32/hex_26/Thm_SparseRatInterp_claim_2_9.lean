-- Prove2me | Theorems.hex_32.hex_26.Thm_SparseRatInterp_claim_2_9
-- name    : SparseRatInterp.claim_2_9
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:04:43.48174+00:00
-- url     : https://prove2.me/theorems/3226589a-89b9-4e84-a6bc-c095c7c0936f
-- title:
--   Claim 2.9 — a reverse-monic polynomial has at most $\deg_{x_0}f$ irreducible factors
-- statement:
--   Let $f\in F[x_0,x]$ be reverse-monic with respect to $x_0$: its free term as a polynomial in $x_0$ is $1$. Then the number of irreducible factors of $f$, counted with multiplicity, is at most $\deg_{x_0}(f)$.
--
--   **Formalization Note** $f$ is an element of `Polynomial (MvPolynomial (Fin n) F)`. The statement is: every multiset of irreducible polynomials whose product divides $f$ has at most $\deg_{x_0}f$ elements.
-- source:
--   A. Chuyoon, A. Shpilka, Factoring Products of Sparse Irreducibles of Bounded Individual Degree via Rational Interpolation, STOC 2027 submission #569 (manuscript sha256 c9be1048…a1d; first version ECCC TR26-108), Claim 2.9, p. 9 ([CS26b, Claim 2.3])

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_b5.hex_8c.Def_SparseLowFactors_BoundedDeg_Normalization
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes

open MvPolynomial SparseLowFactors.BoundedDeg

namespace SparseRatInterp

theorem claim_2_9 {F : Type} [Field F] (n : ℕ)
    (f : Polynomial (MvPolynomial (Fin n) F)) (hf : RevMonic f)
    (S : Multiset (Polynomial (MvPolynomial (Fin n) F))) (hS : ∀ p ∈ S, Irreducible p)
    (hdiv : S.prod ∣ f) :
    S.card ≤ f.natDegree := by sorry

end SparseRatInterp
