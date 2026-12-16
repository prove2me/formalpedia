-- Prove2me | Theorems.hex_3a.hex_f6.Thm_RamanujanPetersson_SpaceFillB_exists_spaceFillingCurve_map_pi1geo_eq_of_ladic
-- name    : RamanujanPetersson.SpaceFillB.exists_spaceFillingCurve_map_pi1geo_eq_of_ladic
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-16T18:54:00.967483+00:00
-- url     : https://prove2.me/theorems/3af6cbb3-23ff-5304-b97c-3fc371a95b63
-- title:
--   Katz's space-filling curves, Corollary 7: for r large and divisible, an l-adic sheaf on the affine plane keeps its geometric monodromy group on the curve y^(q^r) - y = x(x^(q^r) - x)
-- statement:
--   Let $p$ be a prime and $\mathbb F_q$ a finite field of characteristic $p$ with $q$ elements. Write $\mathbb A^2 = \operatorname{Spec} \mathbb F_q[x, y]$. For an integer $r \ge 1$ put $Q = q^r$ and let
--   $$C_r \subset \mathbb A^2 : \qquad y^{Q} - y = x\,(x^{Q} - x)$$
--   be Katz's space-filling curve, with inclusion $i : C_r \to \mathbb A^2$. It contains every point of $\mathbb A^2$ with coordinates in $\mathbb F_{q^r}$. Let $\pi_1$ denote the étale fundamental group (with base point a geometric generic point), and let $\pi_1^{\mathrm{geo}} \subseteq \pi_1$ be the geometric fundamental group, that is the subgroup of the elements which act trivially on the algebraic closure of $\mathbb F_q$. Let $l$ be a prime number, $E$ a finite extension of $\mathbb Q_l$, and let
--   $$\rho : \pi_1(\mathbb A^2) \to \operatorname{GL}_d(E)$$
--   be a continuous representation, that is a lisse $E$-sheaf $\mathcal F$ of rank $d$ on $\mathbb A^2$. **Then** there are integers $r_0$ and $N > 0$ such that for every $r \ge r_0$ which is divisible by $N$, the restriction of $\rho$ to the curve $C_r$ has the same geometric image as $\rho$ itself:
--   $$\rho\big(i_*\, \pi_1^{\mathrm{geo}}(C_r)\big) = \rho\big(\pi_1^{\mathrm{geo}}(\mathbb A^2)\big) \quad\text{inside } \operatorname{GL}_d(E).$$
--
--   Here $i_* : \pi_1(C_r) \to \pi_1(\mathbb A^2)$ is the homomorphism induced by $i$. It is well defined up to conjugation; the choice is fixed by a path $w$ between the base points, that is, by an extension of the ring homomorphism $i^* : \mathbb F_q[x, y] \to \mathbb F_q[x, y]/(y^Q - y - x(x^Q - x))$ to the pro-étale universal coverings.
--
--   In particular $\mathcal F$ and its restriction $\mathcal F|C_r$ have the same geometric monodromy group $G_{\mathrm{geom}}$, the Zariski closure of this image in $\operatorname{GL}_d$.
--
--   (This is Lemma 6, case 2, and Corollary 7 of Katz's paper "Space filling curves over finite fields", for the affine plane, with the condition "$r$ large and divisible" of Katz's later corrections, which is due to Gabber. It allows one to compute the monodromy group of a family with two parameters on one explicit curve over the same finite field. The prime $l$ is arbitrary; $l = p$ is allowed. The proof reduces to representations with finite image by a lemma of Pink: for a compact subgroup $K$ of $\operatorname{GL}_d(E)$ there is one finite quotient of $K$ such that a closed subgroup of $K$ which maps onto this quotient is equal to $K$.)
--
--   **Formalization Note**: The statement imports the published Definitions file `Definitions.Def_RPLib_FX_SpFA_002`, whose import closure is a library on étale fundamental groups and étale sheaves built on Mathlib (all definitions and proofs are sorry-free and use only the standard axioms). For a domain `A` with fraction field `K`, `maxUnram A K` is the maximal subextension of `AlgebraicClosure K` which is unramified over `A` (the compositum of the finite Galois subextensions unramified over `A`), and `Pi1 A K = maxUnram A K ≃ₐ[K] maxUnram A K` with the Krull topology; for `A` normal this is $\pi_1(\operatorname{Spec} A)$. `proChart A K A` is the integral closure of `A` in `maxUnram A K`, that is the coordinate ring of the pro-étale universal covering of $\operatorname{Spec} A$, with its action of `Pi1 A K`. `pi1geo A K p` is the subgroup of the `σ` with `σ x = x` for every constant `x`, that is for every `x : maxUnram A K` with `x ^ p ^ n = x` for some `n ≥ 1`; these are the elements algebraic over the prime field $\mathbb F_p$, so this is the geometric fundamental group.
--
--   The plane is written as `Fq[X][X]` with fraction field `FractionRing Fq[X][X]`: the inner variable `C X` is $x$ and the outer variable `X` is $y$. With `Q = Fintype.card Fq ^ r`, the polynomial `FCn Fq r : Fq[X][X]` is `X ^ Q - (X + C (X ^ (Q + 1) - X ^ 2))`, that is $y^Q - y - x(x^Q - x)$. The coordinate ring of $C_r$ is `BCn Fq r = Fq[X][X] ⧸ Ideal.span {FCn Fq r}`; it is a domain, and `LCn Fq r` is its fraction field. For `r ≥ 1` the ring `BCn Fq r` is integrally closed, so `Pi1 (BCn Fq r) (LCn Fq r)` is the étale fundamental group of $C_r$.
--
--   The map $i_*$ is not taken from a definition of the library but described by its properties. The conclusion gives a ring homomorphism `w` from `proChart` of the plane to `proChart` of the curve which extends the quotient map `Ideal.Quotient.mk` (first clause; `Algebra.ofId` is the structure map of the algebra `proChart … (BCn Fq r)` over `BCn Fq r`), and a group homomorphism `i` from `Pi1` of the curve to `Pi1` of the plane with `w (i σ • b) = σ • w b` (second clause). Since $\mathbb A^2$ is connected and the covering is étale along the curve, `i` is uniquely determined by `w`: it is $i_*$ for the path given by `w`. The third clause is the equality of the two subgroups `(pi1geo …).map (ρ.comp i)` and `(pi1geo …).map ρ` of `GL (Fin d) E`.
--
--   `E` is a field with `NormedField E`, `NormedAlgebra ℚ_[l] E` and `FiniteDimensional ℚ_[l] E`: a finite extension of $\mathbb Q_l$ with a norm that extends the $l$-adic norm. `GL (Fin d) E` is the group of units of the matrix ring with its usual topology, and `hρ` says that `ρ` is continuous for the Krull topology on `Pi1`. The Zariski closures are not part of the formal statement, because the equality of the images contains the equality of their closures.
-- source:
--   N. M. Katz, Space filling curves over finite fields, Math. Res. Lett. 6 (1999), 613-624 (Lemma 6, Corollary 7), and Corrections, Math. Res. Lett. 8 (2001), 689-691; N. M. Katz, Exponential sums and differential equations, Annals of Math. Studies 124 (1990), 8.18; A. Grothendieck, Revêtements étales et groupe fondamental, SGA 1

import Mathlib
import Definitions.hex_8a.hex_09.Def_RPLib_FX_SpFA_002
set_option autoImplicit false

open Polynomial
open RamanujanPetersson RamanujanPetersson.CurveCoh RamanujanPetersson.FibBoundB RamanujanPetersson.SpaceFillA

theorem RamanujanPetersson.SpaceFillB.exists_spaceFillingCurve_map_pi1geo_eq_of_ladic
    (p : ℕ) [Fact p.Prime] (Fq : Type) [Field Fq] [Fintype Fq] [CharP Fq p]
    (l : ℕ) [Fact l.Prime] (E : Type) [NormedField E] [NormedAlgebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] (d : ℕ)
    (ρ : Pi1 Fq[X][X] (FractionRing Fq[X][X]) →* GL (Fin d) E) (hρ : Continuous ρ) :
    ∃ r₀ N : ℕ, 0 < N ∧ ∀ r : ℕ, r₀ ≤ r → N ∣ r →
      ∃ (w : proChart Fq[X][X] (FractionRing Fq[X][X]) Fq[X][X] →+*
          proChart (BCn Fq r) (LCn Fq r) (BCn Fq r))
        (i : Pi1 (BCn Fq r) (LCn Fq r) →* Pi1 Fq[X][X] (FractionRing Fq[X][X])),
        (∀ a : Fq[X][X], w (algebraMap Fq[X][X] _ a) =
          Algebra.ofId (BCn Fq r) _ (Ideal.Quotient.mk (Ideal.span {FCn Fq r}) a)) ∧
        (∀ (σ : Pi1 (BCn Fq r) (LCn Fq r)) (b : proChart Fq[X][X] (FractionRing Fq[X][X]) Fq[X][X]),
          w (i σ • b) = σ • w b) ∧
        (pi1geo (BCn Fq r) (LCn Fq r) p).map (ρ.comp i) =
          (pi1geo Fq[X][X] (FractionRing Fq[X][X]) p).map ρ := by
  sorry
