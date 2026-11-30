-- Prove2me | Theorems.hex_01.hex_c6.Thm_Polynomial_exists_continuousMulEquiv_galois_maxUnramified_away_algClosed_geometric
-- name    : Polynomial.exists_continuousMulEquiv_galois_maxUnramified_away_algClosed_geometric
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-11-28T02:43:22.402229+00:00
-- url     : https://prove2.me/theorems/01c6694a-3cab-42a9-9af9-ca454c1fb3f0
-- title:
--   The geometric fundamental group of $U = \mathbb{A}^1 \setminus Z(g)$ over a finite field: $\pi_1^{\mathrm{geo}}(U) \cong \pi_1(U_{\overline{\mathbb{F}}_q})$
-- statement:
--   Let $\mathbb{F}_q$ be a finite field with $q$ elements, let $g \in \mathbb{F}_q[T]$ be a nonzero polynomial, and let $k$ be an algebraically closed field that is algebraic over $\mathbb{F}_q$ (so $k$ is an algebraic closure $\overline{\mathbb{F}}_q$). Write $U = \mathbb{A}^1 \setminus Z(g) = \mathrm{Spec}\, \mathbb{F}_q[T]_g$, where $\mathbb{F}_q[T]_g = \mathbb{F}_q[T][1/g]$, and $U_k = \mathrm{Spec}\, k[T]_g$ (with $g$ read in $k[T]$).
--
--   For a domain $A$ with fraction field $F$, fix an algebraic closure $\overline{F}$ and let $K_U(A) \subset \overline{F}$ be the compositum of all finite Galois extensions $L/F$ in $\overline{F}$ that are unramified over $A$: for every prime $\mathfrak{P}$ of the integral closure $A_L$ of $A$ in $L$, the only $\sigma \in \mathrm{Gal}(L/F)$ with $\sigma(b) \equiv b \pmod{\mathfrak{P}}$ for all $b \in A_L$ is $\sigma = 1$. With its Krull topology, $\mathrm{Gal}(K_U(A)/F)$ is the étale fundamental group $\pi_1(\mathrm{Spec}\, A)$. Take $A = \mathbb{F}_q[T]_g$ with $F = \mathbb{F}_q(T)$, and $A = k[T]_g$ with any fraction field $F_k$ of $k[T]_g$ (for instance $k(T)$). Let
--
--   $$\pi_1^{\mathrm{geo}} = \{\sigma \in \mathrm{Gal}(K_U(\mathbb{F}_q[T]_g)/\mathbb{F}_q(T)) : \sigma(x) = x \text{ for every } x \in K_U(\mathbb{F}_q[T]_g) \text{ with } x^{q^n} = x \text{ for some } n \ge 1\}$$
--
--   be the subgroup fixing all constants, the geometric fundamental group of $U$ (the kernel of $\pi_1(U) \to \mathrm{Gal}(\overline{\mathbb{F}}_q/\mathbb{F}_q)$), with the subspace topology.
--
--   Then there is a field isomorphism $\iota : K_U(k[T]_g) \to K_U(\mathbb{F}_q[T]_g)$ such that
--
--   1. $\iota$ extends the inclusion $\mathbb{F}_q[T] \subset k[T]$: $\iota(f) = f$ for every $f \in \mathbb{F}_q[T]$, where on the left $f$ is read in $k[T] \to k[T]_g \to F_k$ through $\mathbb{F}_q \subset k$ (in particular $\iota(T) = T$);
--   2. every constant of $K_U(\mathbb{F}_q[T]_g)$ (every $x$ with $x^{q^n} = x$ for some $n \ge 1$) is $\iota(c)$ for some $c \in k$;
--   3. conjugation by $\iota$ is an isomorphism of topological groups
--
--   $$\mathrm{Gal}(K_U(k[T]_g)/F_k) \xrightarrow{\ \sim\ } \pi_1^{\mathrm{geo}}, \qquad \sigma \longmapsto \iota \circ \sigma \circ \iota^{-1}.$$
--
--   So $\pi_1(U_{\overline{\mathbb{F}}_q}) \cong \pi_1^{\mathrm{geo}}(U)$ for every punctured affine line $U = \mathbb{A}^1 \setminus Z(g)$ over $\mathbb{F}_q$: the fundamental group of $U$ over the algebraic closure, computed directly from $k[T]_g$, is the geometric part of the arithmetic fundamental group, and the identification is induced by an explicit field isomorphism sending $T$ to $T$ (so it also matches the decomposition and inertia groups at the punctures $\infty$ and $Z(g)$). This is the case $X = \mathbb{A}^1 \setminus Z(g)$ of the fundamental exact sequence $1 \to \pi_1(X_{\overline{\mathbb{F}}_q}) \to \pi_1(X) \to \mathrm{Gal}(\overline{\mathbb{F}}_q/\mathbb{F}_q) \to 1$ (the case $g = 1$ is the affine line), and it is what allows the compactly supported cohomology $H^0$, $H^1_c$, $H^2_c$ of $U_{\overline{\mathbb{F}}_q}$ with coefficients in a representation of $\pi_1(U)$ to be computed with the arithmetic group and its Frobenius.
--
--   **Formalization Note**: $\mathbb{F}_q$ is `Fq` with `[Field Fq] [Fintype Fq]` and $q$ is `Fintype.card Fq`; `g : Polynomial Fq` with `hg : g ≠ 0`; $k$ is a field with `[IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k]`. $\mathbb{F}_q[T]_g$ is `Localization.Away g` and $k[T]_g$ is `Localization.Away (g.map (algebraMap Fq k))`. The map $\mathbb{F}_q[T]_g \to \mathbb{F}_q(T) = $ `RatFunc Fq` is an instance argument `[Algebra (Localization.Away g) (RatFunc Fq)]` together with `[IsScalarTower (Polynomial Fq) (Localization.Away g) (RatFunc Fq)]`, which forces it to be the canonical map; $F_k$ is a variable field `FK` with `[Algebra (Localization.Away (g.map (algebraMap Fq k))) FK]` and `[IsFractionRing _ FK]`. $\overline{F}$ is `AlgebraicClosure F`. $K_U(\mathbb{F}_q[T]_g)$ and $K_U(k[T]_g)$ are variables `KU`, `KUk` (intermediate fields of `AlgebraicClosure (RatFunc Fq)` over `RatFunc Fq`, resp. of `AlgebraicClosure FK` over `FK`) with defining equations `hKU`, `hKUk`: an `iSup` over the intermediate fields `L` with `FiniteDimensional`, `IsGalois` and the unramifiedness condition; $A_L$ is `integralClosure A L` and the congruence $\sigma(b) \equiv b \pmod{\mathfrak{P}}$ is written elementwise as `∃ c ∈ P, (c : L) = σ b - b`. The Galois groups are `KU ≃ₐ[RatFunc Fq] KU` and `KUk ≃ₐ[FK] KUk` with Mathlib's Krull topology instances; $\pi_1^{\mathrm{geo}}$ is a variable `Γ : Subgroup (KU ≃ₐ[RatFunc Fq] KU)` with membership criterion `hΓ`. The conclusion gives `ι : KUk ≃+* KU` with (1) `ι (P.map (algebraMap Fq k)) = P` for `P : Polynomial Fq` (the left side through `Polynomial k → Localization.Away _ → FK → KUk`, the right side through `Polynomial Fq → RatFunc Fq → KU`), (2) every `x : KU` with `x ^ (Fintype.card Fq) ^ n = x`, `0 < n`, is the image under `ι` of a constant `C c`, `c : k`, and (3) `e : (KUk ≃ₐ[FK] KUk) ≃ₜ* Γ` (a group isomorphism that is a homeomorphism) with `e σ x = ι (σ (ι.symm x))`. The hypotheses are satisfiable (take `Fq = ZMod 2`, `g = X`, `k = AlgebraicClosure (ZMod 2)`, the canonical algebra maps and a fraction field `FK`; `KU`, `KUk` and `Γ` are determined by `hKU`, `hKUk` and `hΓ`), and the groups are infinite (Artin–Schreier and Kummer coverings), so the statement is not vacuous.
-- source:
--   A. Grothendieck, Revêtements étales et groupe fondamental (SGA 1), Lecture Notes in Math. 224, Springer (1971), Exposé V and Exposé IX, §6 (the étale fundamental group and the homotopy exact sequence); J. S. Milne, Étale Cohomology, Princeton University Press (1980), Chapter I, §5; T. Szamuely, Galois Groups and Fundamental Groups, Cambridge Stud. Adv. Math. 117, Cambridge University Press (2009), Section 5.6 (the homotopy exact sequence)

import Mathlib

set_option autoImplicit false

theorem Polynomial.exists_continuousMulEquiv_galois_maxUnramified_away_algClosed_geometric
    (Fq : Type) [Field Fq] [Fintype Fq] (g : Polynomial Fq) (hg : g ≠ 0)
    [Algebra (Localization.Away g) (RatFunc Fq)]
    [IsScalarTower (Polynomial Fq) (Localization.Away g) (RatFunc Fq)]
    (k : Type) [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k]
    (FK : Type) [Field FK] [Algebra (Localization.Away (g.map (algebraMap Fq k))) FK]
    [IsFractionRing (Localization.Away (g.map (algebraMap Fq k))) FK]
    (KU : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq)))
    (hKU : KU = ⨆ L : {L : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq)) //
        FiniteDimensional (RatFunc Fq) L ∧ IsGalois (RatFunc Fq) L ∧
        ∀ P : Ideal (integralClosure (Localization.Away g) L), P.IsPrime →
          ∀ σ : L ≃ₐ[RatFunc Fq] L,
            (∀ b : integralClosure (Localization.Away g) L, ∃ c ∈ P, (c : L) = σ b - b) → σ = 1}, L.1)
    (KUk : IntermediateField FK (AlgebraicClosure FK))
    (hKUk : KUk = ⨆ L : {L : IntermediateField FK (AlgebraicClosure FK) //
        FiniteDimensional FK L ∧ IsGalois FK L ∧
        ∀ P : Ideal (integralClosure (Localization.Away (g.map (algebraMap Fq k))) L), P.IsPrime →
          ∀ σ : L ≃ₐ[FK] L,
            (∀ b : integralClosure (Localization.Away (g.map (algebraMap Fq k))) L,
              ∃ c ∈ P, (c : L) = σ b - b) → σ = 1}, L.1)
    (Γ : Subgroup (KU ≃ₐ[RatFunc Fq] KU))
    (hΓ : ∀ σ : KU ≃ₐ[RatFunc Fq] KU, σ ∈ Γ ↔
      ∀ x : KU, (∃ n : ℕ, 0 < n ∧ x ^ (Fintype.card Fq) ^ n = x) → σ x = x) :
    ∃ ι : KUk ≃+* KU,
      (∀ P : Polynomial Fq,
        ι (algebraMap FK KUk (algebraMap (Localization.Away (g.map (algebraMap Fq k))) FK
            (algebraMap (Polynomial k) (Localization.Away (g.map (algebraMap Fq k)))
              (P.map (algebraMap Fq k))))) =
          algebraMap (RatFunc Fq) KU (algebraMap (Polynomial Fq) (RatFunc Fq) P)) ∧
      (∀ x : KU, (∃ n : ℕ, 0 < n ∧ x ^ (Fintype.card Fq) ^ n = x) →
        ∃ c : k, ι (algebraMap FK KUk (algebraMap (Localization.Away (g.map (algebraMap Fq k))) FK
            (algebraMap (Polynomial k) (Localization.Away (g.map (algebraMap Fq k)))
              (Polynomial.C c)))) = x) ∧
      ∃ e : (KUk ≃ₐ[FK] KUk) ≃ₜ* Γ,
        ∀ (σ : KUk ≃ₐ[FK] KUk) (x : KU), (e σ : KU ≃ₐ[RatFunc Fq] KU) x = ι (σ (ι.symm x)) := by
  sorry
