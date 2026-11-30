-- Prove2me | Theorems.hex_32.hex_82.Thm_WeierstrassEllipticZeta_exists_complex_auxiliary_systems_from_bounded_polynomial_jets
-- name    : WeierstrassEllipticZeta.exists_complex_auxiliary_systems_from_bounded_polynomial_jets
-- status  : Proved
-- author  : @tomasz
-- created : 2026-09-07T11:38:09.768906+00:00
-- url     : https://prove2.me/theorems/32826335-d59b-41ad-858e-de6eb0c5f280
-- title:
--   Auxiliary-system construction with bounded polynomial derivative data
-- statement:
--   Let $L$ be a complex period pair, and let $\omega,u_1,u_2\in\mathbb C$ have regular auxiliary-grid data. Thus integer grid points are distinct, their lattice congruences are determined by their first two coordinates, and every point shifted by $u_1/2$ is outside the lattice. The finite grids have cardinality $A_1A_2A_3$ and shifted radius at most
--
--   $$
--   A_1|u_1|+A_2|u_2|+A_3|\omega|+|u_1|/2.
--   $$
--
--   The data also include the elliptic periodicity formulas and
--
--   $$
--   \zeta(z+n\omega)=\zeta(z)+n\eta(\omega)
--   \qquad(n\in\mathbb Z,\ z\notin\Omega).
--   $$
--
--   Assume the canonical zeta derivative identity and the multiplied elliptic and zeta addition identities at regular arguments. Let $\theta$ be transcendental over $\mathbb Q$, let $\nu\in\mathbb C$, and let $g\in\mathbb Z[X,Y]$ be monic of positive $Y$-degree $r$ with
--
--   $$
--   p(\theta,\nu)=0\iff g\mid p.
--   $$
--
--   For a fixed $d\in\mathbb Z[X]$ with $d(\theta)\ne0$, assume the eighteen auxiliary values admit presentations of $Y$-degree less than $r$ after multiplication by $d(\theta)$. Those values are
--
--   $$
--   g_2/4,g_3/4,\omega,\eta(\omega),u_1/2,u_2,
--   \zeta(u_1/2),\wp(u_1/2),\wp'(u_1/2),\wp''(u_1/2),
--   $$
--
--   $$
--   \wp(u_j),\wp'(u_j),\wp''(u_j),\zeta(u_j)\quad(j=1,2).
--   $$
--
--   In addition, assume the explicit cleared polynomial derivative data. Set
--
--   $$
--   J_v(z)=(z+v,\zeta(v),\wp(v),\wp'(v),\zeta(z),\wp(z),\wp'(z),\wp''(z)),
--   $$
--
--   and let $D$ be the integer polynomial derivation whose values on these eight coordinates are
--
--   $$
--   (1,0,0,0,-X_5,X_6,X_7,12X_5X_6).
--   $$
--
--   For $l_2,l_3\le M$, let $P$ be the explicit polynomial obtained from the multiplied addition identities for
--
--   $$
--   G_v(z)=(z+v)^{l_0}[2(\wp(v)-\wp(z))]^{3M}
--   \wp(z+v)^{l_2}\zeta(z+v)^{l_3}.
--   $$
--
--   The supplied data assert
--
--   $$
--   \deg D^nP\le l_0+5M+n,
--   \qquad G_v^{(n)}(z)=(D^nP)(J_v(z))
--   $$
--
--   whenever $v,z,z+v$ are outside the lattice. The polynomial is fixed before $v,z$ are chosen, and no nonzero-difference hypothesis is imposed on $\wp(v)-\wp(z)$.
--
--   Assume also the following coefficient-length estimates for those same prescribed polynomials, uniformly in all allowed exponents and derivative orders:
--
--   $$
--   \ell(D^nP)\le n!\,2^{41(l_0+M+n)},
--   \qquad \ell(Q)=\sum_m |[X^m]Q|.
--   $$
--
--   This also bounds each coefficient individually. The polynomials are the exact cleared addition polynomials already used in the derivative data; they are not chosen after evaluation.
--
--   Then there exist $a,c>0$ such that every sufficiently large $N$ admits a complex auxiliary system with
--
--   $$
--   b=(3+|\theta|+|\nu|)a,\qquad E<r.
--   $$
--
--   The system has the degree, height, size, and dimension-gap bounds in `ComplexAuxiliarySystem`. Every nonzero vector in its evaluated equation kernel with coordinate magnitudes at most $e^{bN}$ has a nonzero test value of magnitude at most $e^{-cN^2\log N}$. The matrices and finite test family precede the choice of vector.
--
--   This is the remaining auxiliary-system construction with the explicit elliptic derivative identities, degree bounds, and factorial-exponential coefficient bounds supplied. Division-polynomial presentations at grid points, arithmetic substitution and denominator estimates, asymptotic parameter choices, interpolation, and the zero estimate remain to be proved. All original geometric and arithmetic hypotheses are retained.
-- source:
--   Senthil Kumar K (2026), Section 4 Lemma 4, equations (7)-(10) and the coefficient estimate, and Section 5 Lemmas 7-10. The previous auxiliary-system interface is retained, with the explicit coefficient-length bound for its prescribed derivative polynomials supplied as an additional prerequisite. Arithmetic presentations, substitution estimates, interpolation and nonvanishing are still conclusions to establish. https://doi.org/10.1017/S001309152610145X

import Definitions.hex_01.hex_18.Def_WeierstrassEllipticZeta_DifferentialPolynomials
import Definitions.hex_e6.hex_a7.Def_WeierstrassEllipticZeta_AuxiliaryGrids
import Definitions.hex_dc.hex_34.Def_TranscendenceTheory_ComplexAuxiliarySystem
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap

open scoped Polynomial
open Filter

open WeierstrassEllipticZeta

theorem WeierstrassEllipticZeta.exists_complex_auxiliary_systems_from_bounded_polynomial_jets
    (L : PeriodPair) (ω u₁ u₂ : ℂ)
    (h_grid : RegularAuxiliaryGridData L ω u₁ u₂)
    (h_zeta_deriv : ∀ z : ℂ, z ∉ L.lattice →
      HasDerivAt (weierstrassZeta L) (-L.weierstrassP z) z)
    (h_zeta_addition : ∀ z v : ℂ,
      z ∉ L.lattice → v ∉ L.lattice → z + v ∉ L.lattice →
      2 * (L.weierstrassP v - L.weierstrassP z) * weierstrassZeta L (z + v) =
        2 * (weierstrassZeta L z + weierstrassZeta L v) *
          (L.weierstrassP v - L.weierstrassP z) +
        L.derivWeierstrassP v - L.derivWeierstrassP z)
    (h_wp_addition : ∀ z v : ℂ,
      z ∉ L.lattice → v ∉ L.lattice → z + v ∉ L.lattice →
      4 * (L.weierstrassP v - L.weierstrassP z) ^ 2 * L.weierstrassP (z + v) =
        -4 * (L.weierstrassP z + L.weierstrassP v) *
          (L.weierstrassP v - L.weierstrassP z) ^ 2 +
        (L.derivWeierstrassP v - L.derivWeierstrassP z) ^ 2)
    (h_jets : ClearedAdditionJetData L)
    (h_jet_height : ∀ (M l₀ l₂ l₃ : ℕ), l₂ ≤ M → l₃ ≤ M → ∀ n : ℕ,
      (∑ m ∈ (ellipticJetDerivation^[n] (clearedAdditionPolynomial M l₀ l₂ l₃)).support,
        ((ellipticJetDerivation^[n] (clearedAdditionPolynomial M l₀ l₂ l₃)).coeff m).natAbs) ≤
        n.factorial * 2 ^ (41 * (l₀ + M + n)))
    (θ : ℂ) (hθ : Transcendental ℚ θ)
    (ν : ℂ)
    (g : ℤ[X][X]) (hg_monic : g.Monic) (hg_degree : 0 < g.natDegree)
    (hg_kernel : ∀ p : ℤ[X][X],
      p.eval₂ (Polynomial.aeval θ).toRingHom ν = 0 ↔ g ∣ p)
    (d : ℤ[X]) (hd : Polynomial.aeval θ d ≠ 0)
    (h_data : ∀ i : Fin 18, ∃ p : ℤ[X][X],
      p.natDegree < g.natDegree ∧
      p.eval₂ (Polynomial.aeval θ).toRingHom ν = Polynomial.aeval θ d *
        (![L.g₂/4, L.g₃/4, ω, zetaQuasiPeriod L ω, u₁/2, u₂,
        weierstrassZeta L (u₁/2), L.weierstrassP (u₁/2),
        L.derivWeierstrassP (u₁/2), deriv L.derivWeierstrassP (u₁/2),
        L.weierstrassP u₁, L.derivWeierstrassP u₁, deriv L.derivWeierstrassP u₁,
        weierstrassZeta L u₁, L.weierstrassP u₂, L.derivWeierstrassP u₂,
        deriv L.derivWeierstrassP u₂, weierstrassZeta L u₂] i)) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧
      ∀ᶠ N : ℕ in Filter.atTop,
        ∃ S : TranscendenceTheory.ComplexAuxiliarySystem
          θ ν a ((3 + ‖θ‖ + ‖ν‖) * a) c N,
          S.yDegree < g.natDegree := by sorry
