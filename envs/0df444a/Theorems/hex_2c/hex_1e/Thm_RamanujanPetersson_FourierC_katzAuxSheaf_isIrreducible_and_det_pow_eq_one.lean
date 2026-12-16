-- Prove2me | Theorems.hex_2c.hex_1e.Thm_RamanujanPetersson_FourierC_katzAuxSheaf_isIrreducible_and_det_pow_eq_one
-- name    : RamanujanPetersson.FourierC.katzAuxSheaf_isIrreducible_and_det_pow_eq_one
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-16T16:14:34.316939+00:00
-- url     : https://prove2.me/theorems/2c1ed057-a41b-5643-85ec-91ba736c678a
-- title:
--   Katz's auxiliary sheaf G_1 = R^1 pr_!(L_psi(T^N + aT + bT^e) (x) F) on the affine plane: geometrically irreducible over E_lambda, determinant of finite order
-- statement:
--   Let $p$ be a prime, $\mathbb F_q$ a finite field of characteristic $p$, $K$ an algebraic closure of $\mathbb F_q$, and $\ell \ne p$ a prime. Let $\mathcal O$ be a discrete valuation ring with uniformizer $\varpi$, residue field $\kappa$ and fraction field $E$ (the case of interest is the ring of integers $\mathcal O_\lambda$ of a finite extension $E_\lambda$ of $\mathbb Q_\ell$). Let $N, e, r$ be natural numbers with $N > 1$ and $p \nmid N$. Write $\mathbb A^1_K = \operatorname{Spec} K[T]$ and $\mathbb A^2_K = \operatorname{Spec} K[a, b]$, and let $\pi_1(\mathbb A^i_K)$ be their étale fundamental groups (with base point the geometric generic point).
--
--   *The sheaves at a finite level.* For a finite local ring $\Lambda$, an additive character $\psi : \mathbb F_q \to \Lambda$ (into the multiplicative monoid of $\Lambda$) and a lisse étale sheaf $\mathcal F$ of $\Lambda$-modules on $\mathbb A^1_K$ consider
--   $$\mathcal L_\psi(T^N) \otimes \mathcal F \ \text{ on } \mathbb A^1_K, \qquad G_1(\mathcal F) = R^1\mathrm{pr}_!\big(\mathcal L_\psi(T^N + aT + bT^e) \otimes \mathrm{pr}_T^*\mathcal F\big)\ \text{ on } \mathbb A^2_K,$$
--   where $\mathcal L_\psi(f)$ is the Artin-Schreier sheaf of the function $f$, and $\mathrm{pr}_T$, $\mathrm{pr}$ are the projections of $\mathbb A^1_K \times \mathbb A^2_K$ to $\mathbb A^1_K$ and $\mathbb A^2_K$. $G_1(\mathcal F)$ is Katz's *auxiliary sheaf*: its stalk at $(a, b)$ is $H^1_c(\mathbb A^1_K, \mathcal L_\psi(T^N + aT + bT^e) \otimes \mathcal F)$.
--
--   *The lattices.* Let $T_F$ be a free, $\varpi$-adically precomplete $\mathcal O$-module with an $\mathcal O$-linear action $\rho_F$ of $\pi_1(\mathbb A^1_K)$, and $T_G$ a free $\mathcal O$-module of finite rank with an $\mathcal O$-linear action $\rho_G$ of $\pi_1(\mathbb A^2_K)$. Assume that for every $n \ge 1$ there are a finite local ring $\Lambda_n$ with a surjection $\mathcal O \to \Lambda_n$ of kernel $(\varpi^n)$, in which some power of $\ell$ is $0$, a character $\psi_n : \mathbb F_q \to \Lambda_n$ such that $\psi_n(a) - 1$ is a unit for some $a$, and a lisse sheaf $\mathcal F_n$ of $\Lambda_n$-modules on $\mathbb A^1_K$ such that
--
--   1. the stalks of $\mathcal F_n$ at the closed points are free of finite positive rank, and all breaks of $\mathcal F_n$ at $\infty$ are $< N$, in the sense that the upper-numbering ramification group $I^N$ at $\infty$ acts trivially on the generic stalk of $\mathcal F_n$;
--   2. for all $a, b \in K$ the group $H^1_c(\mathbb A^1_K, \mathcal F_n \otimes \mathcal L_{\psi_n}(T^N + aT + bT^e))$ is a free $\Lambda_n$-module of rank $r$, and $G_1(\mathcal F_n)$ is lisse;
--   3. $T_F/\varpi^n T_F$ is, $\pi_1(\mathbb A^1_K)$-equivariantly, the generic geometric stalk of $\mathcal L_{\psi_n}(T^N) \otimes \mathcal F_n$, and $T_G/\varpi^n T_G$ is, $\pi_1(\mathbb A^2_K)$-equivariantly, the generic geometric stalk of $G_1(\mathcal F_n)$.
--
--   (So $T_F$ and $T_G$ are the representations of the geometric fundamental groups attached to the $\lambda$-adic sheaves $\mathcal L_\psi(T^N) \otimes \mathcal F$ and $G_1(\mathcal F)$.) **Then**
--
--   - if $E \otimes_{\mathcal O} T_F$ is an irreducible representation of $\pi_1(\mathbb A^1_K)$ over $E$, then $E \otimes_{\mathcal O} T_G$ is an irreducible representation of $\pi_1(\mathbb A^2_K)$ over $E$;
--   - the determinant of $T_G$ is a character of finite order, of order dividing $\#\kappa^\times$: $\det(\rho_G(g))^{\#\kappa^\times} = 1$ for all $g \in \pi_1(\mathbb A^2_K)$.
--
--   (These are the two facts on the auxiliary sheaf $G_1$ which Katz uses in his proof of the Riemann hypothesis for curves with coefficients, in the spirit of Weil II: $G_1$ is geometrically irreducible, because its restriction to the line $b = 0$ is the naive Fourier transform of the irreducible sheaf $\mathcal L_\psi(T^N) \otimes \mathcal F$, and its determinant is geometrically of finite order, because $\pi_1(\mathbb A^2_K)$ has no nontrivial finite abelian quotient of order prime to $p$, so that a character of it with values in $\mathcal O^\times$ has trivial $\ell$-part. Together with the calculation of the fourth moment they give that the geometric monodromy group of $G_1$ is large.)
--
--   **Formalization Note**: The statement imports the published Definitions file `Definitions.Def_RPLib_FX_FourC_008`, whose import closure is a library of étale sheaf theory (compact support, proper base change, Artin-Schreier sheaves, ramification at infinity, étale fundamental groups, naive Fourier transforms) built on Mathlib (all definitions and proofs are sorry-free and use only the standard axioms). The objects are: `EtSh Λ X` = sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`, with its tensor product `⊗`; `A1 K = Spec (CommRingCat.of K[X])` (the variable `X` is $T$ above) and `AnP K 2 = Spec (CommRingCat.of (MvPolynomial (Fin 2) K))`, with coordinates $a, b$ = `MvPolynomial.X 0`, `MvPolynomial.X 1`. `P1K K` and `P2K K` are `Pi1 K[X] (FractionRing K[X])` and `Pi1 (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))`, where `Pi1 A F = maxUnram A F ≃ₐ[F] maxUnram A F` is the Galois group of the maximal subextension of an algebraic closure of `F` that is unramified over `A`, that is $\pi_1(\operatorname{Spec} A)$. `repE E ρ` is the base change $E \otimes_{\mathcal O} \rho$, with `(repE E ρ) g = (ρ g).baseChange E`, and `Representation.IsIrreducible` is Mathlib's notion (the representation is nonzero and has no subrepresentations other than $0$ and itself). `IsLocalRing.ResidueField O` is $\kappa$; if it is infinite, then `Nat.card` is $0$ and the second claim is empty, but the hypothesis `L` forces it to be finite.
--
--   `KatzLevel Fq K l N e r ϖ ρF ρG n` is the structure of the data at level `n`. Its fields are: the finite local ring `Λ`; the surjective ring homomorphism `φ : O →+* Λ` with kernel `Ideal.span {ϖ ^ n}`, for which `φ ϖ` generates the maximal ideal of `Λ` and `φ ϖ ^ m ≠ 0` for `m < n`; `m` with `((l ^ m : ℕ) : Λ) = 0`; `ψ : AddChar Fq Λ` with `∃ a, IsUnit (ψ a - 1)`; the sheaf `F : EtSh Λ (A1 K)` with `IsLisse Λ F` (locally constant with finitely generated values: `∀ x, ∃ (U : X.Etale) (v : U.left), U.hom v = x ∧ ∃ M : ModuleCat Λ, Module.Finite Λ M ∧ Nonempty ((pull U.hom Λ).obj F ≅ constSh Λ U.left M)`); `basis` (the stalk at the geometric point `geomPtAt x` over each closed point `x` has a basis indexed by `Fin (r + 1)` for some `r`); `brk : EtH2W.UpperTriv K F N`, the condition on the breaks: for every prime `Q` above $\infty$ of the integral closure of `K[X]` (the chart with coordinate $1/T$) in the separable closure of its fraction field there is a finite Galois extension `L0` of the fraction field such that every element of the generic Galois group whose restriction to `L0` lies in the upper-numbering ramification group with index `N` of the inertia group of `Q ∩ L0` acts trivially on the generic stalk of `F`; `count : K4C Fq K Λ ψ F N e r`, which says that for all `a b : K` the module `(A1.cpt K).Hc Λ Set.univ (F ⊗ Lpsi Fq Λ ψ (A1 K) _ (X ^ N + C a * X + C b * X ^ e)) 1` has a basis indexed by `Fin r` (`A1.cpt K` is the compactification $\mathbb A^1_K \subset \mathbb P^1_K$ and `Hc … 1` is $H^1_c$); `lisG`, the lisseness of $G_1$; and the two semilinear reduction maps `rF`, `rG` from `TF` and `TG` to the stalks at the generic geometric points of `twSh Fq K Λ ψ N F` and `auxR Fq K Λ ψ F N e 1`, with `redF`, `redG : IsRed φ ϖ n …`, which say that the map is surjective, has kernel $\varpi^n T$ and commutes with the actions of the fundamental groups.
--
--   Here `Lpsi Fq Λ ψ X ι f` = the Artin-Schreier sheaf $\mathcal L_\psi(f)$ of a global function `f` on `X`; `twSh Fq K Λ ψ N F` = `Lpsi … (X ^ N) ⊗ F` = $\mathcal L_\psi(T^N) \otimes \mathcal F$; `auxR Fq K Λ ψ F N e q` = `(((A1.cpt K).baseChange (AnP.toSpecK K 2)).Rshriek Λ q).obj (famSh …)` = $R^q\mathrm{pr}_!(\mathcal L_\psi(T^N + aT + bT^e) \otimes \mathrm{pr}_T^*\mathcal F)$, computed with the compactification $\mathbb A^1 \times \mathbb A^2 \subset \mathbb P^1 \times \mathbb A^2$ (`Rshriek Λ q` = extension by zero followed by the `q`-th right derived functor of the direct image). `EssSurj.fibRep A F G hG` = the action of `Pi1 A F` on the stalk of the lisse sheaf `G` at the generic geometric point `GenBr.genPt A` of `Spec A`.
--
--   The levels are not assumed to be compatible with each other beyond conditions 1 to 3; in the application $\mathcal F_n = \mathcal F \otimes \mathcal O/\varpi^n$ for one lisse sheaf $\mathcal F$ of free $\mathcal O_\lambda$-modules. By the Grothendieck-Ogg-Shafarevich formula the hypothesis `count` and the lisseness of $G_1$ hold for such a sheaf with $r = \operatorname{rk}(\mathcal F)(N-1)$ as soon as its breaks at $\infty$ are $< N$ and $e < N$; they are kept as hypotheses. The hypotheses are satisfiable: for instance $\mathcal F$ the constant sheaf $\mathcal O_\lambda$ (with $\mathcal O_\lambda$ containing the values of $\psi$), for which $E \otimes T_F$ is a character, hence irreducible, and $G_1$ has rank $N - 1$.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the auxiliary sheaf of the proof of the target theorem); P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980), 137-252; G. Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de Weil, Publ. Math. IHES 65 (1987), 131-210

import Mathlib
import Definitions.hex_01.hex_ac.Def_RPLib_FX_FourC_008
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtFinite RamanujanPetersson.EtSpecial RamanujanPetersson.FourierA RamanujanPetersson.AuxSheaf RamanujanPetersson.FourierC

theorem RamanujanPetersson.FourierC.katzAuxSheaf_isIrreducible_and_det_pow_eq_one
    (p : ℕ) [Fact p.Prime] (Fq K : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [Field K] [IsAlgClosed K]
    [Algebra Fq K] [Algebra.IsAlgebraic Fq K] (l : ℕ) [Fact l.Prime] (hlp : l ≠ p)
    (N e r : ℕ) (hN : 1 < N) (hpN : ¬ p ∣ N)
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (ϖ : O) (hϖ : Irreducible ϖ)
    (E : Type) [Field E] [Algebra O E] [IsFractionRing O E]
    (TF : Type) [AddCommGroup TF] [Module O TF] [Module.Free O TF] [IsPrecomplete (Ideal.span {ϖ}) TF]
    (TG : Type) [AddCommGroup TG] [Module O TG] [Module.Free O TG] [Module.Finite O TG]
    (ρF : Representation O (P1K K) TF) (ρG : Representation O (P2K K) TG)
    (L : ∀ n : ℕ, 1 ≤ n → KatzLevel Fq K l N e r ϖ ρF ρG n) :
    ((repE E ρF).IsIrreducible → (repE E ρG).IsIrreducible) ∧
      ∀ g : P2K K, LinearMap.det (ρG g) ^ Nat.card (IsLocalRing.ResidueField O)ˣ = 1 := by
  sorry
