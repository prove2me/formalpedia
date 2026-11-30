-- Prove2me | Theorems.hex_23.hex_ab.Thm_SparseRatInterp_local_denominator_scalar
-- name    : SparseRatInterp.local_denominator_scalar
-- status  : Proved
-- author  : @queelius
-- created : 2026-11-30T14:52:42.470413+00:00
-- url     : https://prove2.me/theorems/23ab52dc-633f-5ea7-adc6-d1b733bf8289
-- title:
--   A common multiple of local reduced denominators recovers the denominator up to a scalar
-- statement:
--   Let $R$ be a domain embedded in a field $K$. Let $Q,D$ be polynomials in $R[u]$, with $Q$ nonzero and $D$ dividing $Q$. For each numerator $A_i$, suppose the interpolation polynomials $P_i,B_i$ satisfy $A_iB_i=QP_i$ and $B_i$ divides $D$. If $Q$ and all $A_i$ are jointly coprime in $K[u]$, then $Q=rD$ for some nonzero scalar $r$ in $R$.
-- source:
--   Chuyoon and Shpilka, Factoring Products of Sparse Irreducibles of Bounded Individual Degree via Rational Interpolation, STOC 2027 #569, Lemma 4.2, p. 13. https://eccc.weizmann.ac.il/report/2026/108/. Algebraic denominator-recovery step after interpolation.

import Mathlib
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes

namespace SparseRatInterp

theorem local_denominator_scalar 
    {R K I : Type*} [CommRing R] [IsDomain R] [Field K]
    (ι : R →+* K) (hι : Function.Injective ι)
    (Q D : Polynomial R) (A P B : I → Polynomial R)
    (hQ : Q ≠ 0) (hDQ : D ∣ Q)
    (hBD : ∀ i, B i ∣ D)
    (hrel : ∀ i, A i * B i = Q * P i)
    (hcop : JointCoprime (Q.map ι) (fun i => (A i).map ι)) :
    ∃ r : R, r ≠ 0 ∧ Q = Polynomial.C r * D := by sorry

end SparseRatInterp
