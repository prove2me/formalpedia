-- Prove2me | Theorems.hex_22.hex_9f.Thm_RamanujanPetersson_EtOrth_rshriek_lpsi_linear_tensor_isZero_and_hc_zero_line
-- name    : RamanujanPetersson.EtOrth.rshriek_lpsi_linear_tensor_isZero_and_hc_zero_line
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-09T16:41:08.142521+00:00
-- url     : https://prove2.me/theorems/229fabbc-7e07-5a3a-b59d-1f9c0fab17f2
-- title:
--   Fourier orthogonality for Artin-Schreier sheaves: $R^q \mathrm{pr}_!(\mathcal{L}_\psi(g + t h) \otimes \mathrm{pr}^* M) = 0$ for $q \ne 2$, and vanishing of $H^0_c$ of $R^1$ along a line
-- statement:
--   Let $\mathbb{F}_q$ be a finite field, $K$ an algebraically closed field that is algebraic over $\mathbb{F}_q$ (so $K$ is an algebraic closure of $\mathbb{F}_q$), $\ell$ a prime with $\ell \ne 0$ in $K$, $\Lambda$ a finite commutative ring with $\ell^m = 0$ in $\Lambda$ for some $m$, and $\psi\colon (\mathbb{F}_q, +) \to (\Lambda, \cdot)$ an additive character (any character; it may be trivial). All sheaves are étale sheaves of $\Lambda$-modules, and $\otimes$ is the tensor product over $\Lambda$. For a $K$-scheme $Y$ and $f \in \Gamma(Y, \mathcal{O}_Y)$, $\mathcal{L}_\psi(f)$ is the Artin-Schreier sheaf on $Y$ attached to $f$: the pullback, along the map $Y \to \mathbb{A}^1_{\mathbb{F}_q}$ classifying $f$, of the sheaf attached to the Artin-Schreier covering $y \mapsto y^q - y$ of $\mathbb{A}^1_{\mathbb{F}_q}$ (Galois group $\mathbb{F}_q$) and the character $\psi^{-1}$. Say that a sheaf $M$ on a scheme $X$ has free closed stalks if for every closed point $x$ of $X$ the stalk of $M$ at the geometric point $\operatorname{Spec} \kappa(x)^{\mathrm{sep}} \to X$ is a free $\Lambda$-module of finite positive rank.
--
--   1. (Relative orthogonality.) Let $S$ be a noetherian scheme, locally of finite type over $K$, let $g, h \in \Gamma(S, \mathcal{O}_S)$, and let $M$ be a sheaf on $S$ with free closed stalks. On $\mathbb{A}^1_S = \mathbb{A}^1_K \times_K S$, with coordinate $t$ and projection $\mathrm{pr}\colon \mathbb{A}^1_S \to S$, put $\mathcal{K} = \mathcal{L}_\psi(g + t h) \otimes \mathrm{pr}^* M$. Then
--   $$R^q \mathrm{pr}_! \, \mathcal{K} = 0 \quad \text{for every } q \ne 2.$$
--
--   2. (Orthogonality on lines.) Let $P, L \in K[T]$ and let $M$ be a lisse sheaf on $\mathbb{A}^1_T$ (locally constant with finitely generated values) with free closed stalks. On $\mathbb{A}^1_T \times_K \mathbb{A}^1_s$, with projections $\mathrm{pr}_T$ and $\mathrm{pr}_s$, put $\mathcal{K} = \mathcal{L}_\psi(P(T) + s L(T)) \otimes \mathrm{pr}_T^* M$. Then
--   $$H^0_c(\mathbb{A}^1_s, R^1 \mathrm{pr}_{s!} \, \mathcal{K}) = 0.$$
--
--   Here $R^q \mathrm{pr}_!$ is computed with the compactification $\mathbb{A}^1_S \subset \mathbb{P}^1_S \xrightarrow{\ \overline{\mathrm{pr}}\ } S$, $R^q \mathrm{pr}_! = R^q \overline{\mathrm{pr}}_* \circ j_!$ with $j_!$ the extension by zero, and $H^n_c(\mathbb{A}^1_K, G) = H^n(\mathbb{P}^1_K, j_! G)$.
--
--   (Part 1 is the sheaf-theoretic form of the orthogonality $\sum_{t \in \mathbb{F}_q} \psi(a + b t) = 0$ for $b \ne 0$: over a geometric point of $S$ where $g = a$ and $h = b$, the fibre of $\mathcal{K}$ is $\mathcal{L}_\psi(a + b t) \otimes M_{\bar s}$; for $b \ne 0$ the sheaf $\mathcal{L}_\psi(a + b t)$ has $H^0_c = H^1_c = 0$ on $\mathbb{A}^1$, and for $b = 0$ it is constant, again with $H^0_c = H^1_c = 0$; proper base change and the projection formula give $R^q \mathrm{pr}_! \mathcal{K} = 0$ for $q \le 1$, and $q \ge 3$ vanishes because $\mathrm{pr}$ has relative dimension one. Only $R^2 \mathrm{pr}_!$, supported on $h = 0$, survives. Part 2 follows from part 1 over $S = \mathbb{A}^1_T$: $R^0 \mathrm{pr}_{s!} \mathcal{K} = 0$, so the Leray spectral sequence for $\mathrm{pr}_s$ gives $H^0_c(\mathbb{A}^1_s, R^1 \mathrm{pr}_{s!} \mathcal{K}) \cong H^1_c(\mathbb{A}^1 \times \mathbb{A}^1, \mathcal{K})$, which vanishes by part 1 and the Leray spectral sequence for $\mathrm{pr}_T$. For $P = 0$ and $L = T$ the sheaf $R^1 \mathrm{pr}_{s!}\mathcal{K}$ is the naive Fourier transform of $M$.)
--
--   **Formalization Note**: The statement imports the published Definitions file `Definitions.Def_RPLib_FX_Lisse2D_011`, whose import closure is a library of étale sheaf theory on schemes built on Mathlib (all definitions and proofs are sorry-free and use only the standard axioms). The objects are: `EtSh Λ X` = sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ` (with the tensor product `⊗` of its monoidal structure, the sheafified tensor product over $\Lambda$); `pull f Λ` = the pullback functor $f^*$ (the left adjoint of the pushforward, `sheafPullback` along the base-change functor of small étale sites); `A1 K` = `Spec (CommRingCat.of K[X])` with structure map `A1.toSpecK K`, and $\mathbb{A}^1_S$ = `pullback (A1.toSpecK K) gS` for the structure map `gS : S ⟶ Spec K` (first factor $\mathbb{A}^1_K$, second factor $S$; $\mathrm{pr}$ = `pullback.snd`); `linP K gS g h` = $\mathrm{pr}^* g + t \cdot \mathrm{pr}^* h \in \Gamma(\mathbb{A}^1_S, \mathcal{O})$, where $t$ is the pullback of $X$ along `pullback.fst` and $\mathrm{pr}^*$ is `(pullback.snd _ _).appTop`; `ιP Fq K gS` = the $\mathbb{F}_q$-structure `Fq →+* Γ(A^1_S, ⊤)` ($\mathbb{F}_q \to K \to \Gamma(\mathbb{A}^1_S, \mathcal{O})$ along `pullback.snd ≫ gS`); `Lpsi Fq Λ ψ X ι f` = the pullback of the universal Artin-Schreier sheaf `Lu` on `Spec` $(\mathbb{F}_q[y]^{\mathbb{F}_q}) \cong \mathbb{A}^1_{\mathbb{F}_q}$ (the sheaf of the Galois cover $\operatorname{Spec}\mathbb{F}_q[y]$ with group $\mathbb{F}_q$ acting by translation and the representation $c \mapsto \psi(-c)$ on $\Lambda$) along the classifying map of $f$ (`y^q - y ↦ f`), for the $\mathbb{F}_q$-structure `ι`. `A1.cpt K` = the compactification $\mathbb{A}^1_K \subset \mathbb{P}^1_K \to \operatorname{Spec} K$ (a `Cpt (A1.toSpecK K)`: open immersion `j` = the standard chart of `P1 K` = `Proj K[X₀, X₁]`, closed immersion `i` = the identity, proper map `fbar : P1 K ⟶ Spec K`), and `A1.cptOver K gS` = its base change `(A1.cpt K).baseChange gS` along `gS`, a compactification of $\mathrm{pr}$ = `pullback.snd (A1.toSpecK K) gS` with proper map `fbar` = `pullback.snd : P1 K ×_K S ⟶ S`. For a compactification `c`, `c.Rshriek Λ q` = `c.ext Λ ⋙ (push c.fbar Λ).rightDerived q` with `c.ext Λ` = `lsh c.j Λ ⋙ push c.i Λ` ($i_* j_!$, `lsh` = the left adjoint $j_!$ of restriction along the open immersion), so `(A1.cptOver K gS).Rshriek Λ q` $= R^q \mathrm{pr}_!$; `c.Hc Λ S G n` = `Ext^n(Λ_P, i_* j_! (cut Λ S G))` in étale sheaves of $\Lambda$-modules on the compactifying scheme `P`, where `cut Λ S G` restricts `G` to a locally closed subset `S` and extends by zero (for `S = Set.univ` it is isomorphic to `G`), so `(A1.cpt K).Hc Λ Set.univ G 0` $= H^0_c(\mathbb{A}^1_K, G)$. `geomPtAt x` is the geometric point $\operatorname{Spec}$ (`SeparableClosure` of the residue field $\kappa(x)$) $\to X$ and `(geomPtAt x).stalkF Λ` its stalk (fibre) functor; free closed stalks are `∃ r, Nonempty (Module.Basis (Fin (r + 1)) Λ _)` at every closed point. `IsLisse Λ M` says every point lies in the image of some étale `U ⟶ X` with `M|_U` isomorphic to the constant sheaf of a finitely generated $\Lambda$-module. In part 2, `P l' : Γ(A1 K, ⊤)` ($\cong K[T]$ via `Scheme.ΓSpecIso`); the sheaf $\mathcal{L}_\psi(P(T) + s\,l'(T)) \otimes \mathrm{pr}_T^* M$ is first built as in part 1 with $S = \mathbb{A}^1_T$ (on `pullback (A1.toSpecK K) (A1.toSpecK K)` with first factor the line coordinate $s$ and second factor $T$) and then pulled back along the swap `(pullbackSymmetry _ _).hom`, so that the first factor is $T$ and the second is $s$; then `A1.cptOver K (A1.toSpecK K)` compactifies $\mathrm{pr}_s$ = `pullback.snd`, and the conclusion is `Subsingleton` of $H^0_c(\mathbb{A}^1_s, R^1 \mathrm{pr}_{s!} \mathcal{K})$. Vanishing of a sheaf is `IsZero`. The hypothesis $\ell^m = 0$ is `((l ^ m : ℕ) : Λ) = 0`. The statement is not vacuous: e.g. $\mathbb{F}_q = \mathbb{F}_2$, $K = \overline{\mathbb{F}}_2$, $\ell = 3$, $\Lambda = \mathbb{Z}/3$, $m = 1$, any $\psi$, and in part 1 $S = \operatorname{Spec} K$ or $S = \mathbb{A}^1_K$ with $M$ the constant sheaf $\Lambda_S$, in part 2 $M = \Lambda_{\mathbb{A}^1}$ (lisse with stalks free of rank one), satisfy all hypotheses.
-- source:
--   G. Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de Weil, Publ. Math. IHÉS 65 (1987), §1 (orthogonality of L_ψ(t·h), Fourier transform on the affine line); P. Deligne, SGA 4 1/2, Sommes trigonométriques; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups (Ann. of Math. Studies 116), Ch. 2; obligations FOV-REL and FOV-LINE of S4-EtOrth of the Ramanujan-Petersson formalization

import Mathlib
import Definitions.hex_1a.hex_60.Def_RPLib_FX_Lisse2D_011

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth

theorem RamanujanPetersson.EtOrth.rshriek_lpsi_linear_tensor_isZero_and_hc_zero_line
    (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
    [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [Finite Λ]
    (l : ℕ) (hl : l.Prime) (hlK : (l : K) ≠ 0) (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)
    (ψ : AddChar Fq Λ) :
    (∀ (S : Scheme.{0}) [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS]
      (g h : Γ(S, ⊤)) (M : EtSh Λ S),
      (∀ x : S, IsClosed ({x} : Set S) →
        ∃ r : ℕ, Nonempty (Module.Basis (Fin (r + 1)) Λ (((geomPtAt x).stalkF Λ).obj M))) →
      ∀ q : ℕ, q ≠ 2 →
        IsZero (((A1.cptOver K gS).Rshriek Λ q).obj
          (Lpsi Fq Λ ψ _ (ιP Fq K gS) (linP K gS g h) ⊗ (pull (pullback.snd (A1.toSpecK K) gS) Λ).obj M))) ∧
    (∀ (P l' : Γ(A1 K, ⊤)) (M : EtSh Λ (A1 K)), IsLisse Λ M →
      (∀ x : A1 K, IsClosed ({x} : Set (A1 K)) →
        ∃ r : ℕ, Nonempty (Module.Basis (Fin (r + 1)) Λ (((geomPtAt x).stalkF Λ).obj M))) →
      Subsingleton ((A1.cpt K).Hc Λ Set.univ
        (((A1.cptOver K (A1.toSpecK K)).Rshriek Λ 1).obj
          ((pull (pullbackSymmetry (A1.toSpecK K) (A1.toSpecK K)).hom Λ).obj
            (Lpsi Fq Λ ψ _ (ιP Fq K (A1.toSpecK K)) (linP K (A1.toSpecK K) P l') ⊗
              (pull (pullback.snd (A1.toSpecK K) (A1.toSpecK K)) Λ).obj M))) 0)) := by
  sorry
