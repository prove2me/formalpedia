-- Prove2me | Theorems.hex_12.hex_1f.Thm_RamanujanPetersson_EtPD2B_exists_natural_surjective_hc_four_affinePlane_coinvariants
-- name    : RamanujanPetersson.EtPD2B.exists_natural_surjective_hc_four_affinePlane_coinvariants
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-09T11:54:24.320407+00:00
-- url     : https://prove2.me/theorems/121fe074-8785-57f4-bee1-a3afb5877d28
-- title:
--   $H^4_c(\mathbb{A}^2_K, G)$ surjects, naturally in $G$, onto the $\pi_1$-coinvariants of the generic stalk of a lisse étale sheaf $G$ on the affine plane
-- statement:
--   Let $K$ be an algebraically closed field, let $\ell$ be a prime with $\ell \neq 0$ in $K$, let $m \in \mathbb{N}$, and let $\Lambda$ be a finite (noetherian) commutative ring with $\ell^m \cdot \Lambda = 0$. Let $F$ be a field of fractions of $K[x, y]$. Let $\mathbb{A}^2_K$ be the affine plane, realized as $\mathbb{A}^1_K \times_K (\mathbb{A}^1_K \times_K \operatorname{Spec} K)$ with the compactification $\mathbb{A}^2_K \subset (\mathbb{P}^1_K)^2 \to \operatorname{Spec} K$ (product of the standard charts $j\colon \mathbb{A}^1_K \hookrightarrow \mathbb{P}^1_K$), and let $a\colon \mathbb{A}^2_K \xrightarrow{\sim} \operatorname{Spec} K[x, y]$ be the canonical isomorphism. Compactly supported cohomology is $H^n_c(\mathbb{A}^2_K, F) = \operatorname{Ext}^n(\Lambda_{(\mathbb{P}^1_K)^2}, j_! F)$, Ext in the abelian category of étale sheaves of $\Lambda$-modules on $(\mathbb{P}^1_K)^2$, with $j_!$ the extension by zero; it is functorial in $F$.
--
--   For a lisse étale sheaf $G$ of $\Lambda$-modules on $\operatorname{Spec} K[x, y]$ (locally on the étale site isomorphic to the constant sheaf of a finitely generated $\Lambda$-module) let $G_{\bar\eta}$ be its stalk at the geometric generic point, let $\pi_1 = \operatorname{Gal}(F_U/F)$ be the Galois group of the maximal extension $F_U$ of $F$ unramified over $K[x, y]$, and let $\rho_G$ be the fibre representation of $\pi_1$ on $G_{\bar\eta}$ (the Galois action on the generic stalk, which factors through $\pi_1$ because $G$ is lisse). Write $N_G = (G_{\bar\eta})_{\pi_1} = G_{\bar\eta} / \langle \rho_G(\sigma)v - v \rangle$ for the coinvariants, and $\varphi_*\colon N_G \to N_{G'}$ for the map induced by a morphism $\varphi\colon G \to G'$ on generic stalks.
--
--   Then there is a family of $\Lambda$-linear maps $c_G\colon H^4_c(\mathbb{A}^2_K, a^*G) \to N_G$, indexed by the lisse sheaves $G$ on $\operatorname{Spec} K[x, y]$, such that every $c_G$ is surjective and the family is natural: $c_{G'} \circ H^4_c(\mathbb{A}^2_K, a^*\varphi) = \varphi_* \circ c_G$ for every morphism $\varphi\colon G \to G'$ of lisse sheaves.
--
--   (Classically $H^4_c(\mathbb{A}^2_K, G) \cong (G_{\bar\eta})_{\pi_1}(-2)$ by the trace map of SGA 4, Exposé XVIII, the top-degree case of Poincaré duality on the smooth surface $\mathbb{A}^2_K$. In the formalization $c_G$ is obtained from the canonical quotient $G \twoheadrightarrow (N_G)_{\mathbb{A}^2}$ onto the constant sheaf of the coinvariants, right exactness of $H^4_c(\mathbb{A}^2_K, -)$ (as $H^5_c(\mathbb{A}^2_K, -) = 0$), and the identification $H^4_c(\mathbb{A}^2_K, M_{\mathbb{A}^2}) \cong M$ for finite $\Lambda$-modules $M$ via the trace.)
--
--   **Formalization Note**: The statement imports the published Definitions file `Definitions.Def_RPLib_FX_EtPD2B_010`, whose import closure is a library of étale sheaf theory on schemes, curves and Galois groups built on Mathlib (all definitions and proofs are sorry-free and use only the standard axioms). The objects in the statement are: `EtSh Λ X` = sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse Λ G` = `∀ x, ∃ (U : X.Etale) (v : U.left), U.hom v = x ∧ ∃ M : ModuleCat Λ, Module.Finite Λ M ∧ Nonempty ((pull U.hom Λ).obj G ≅ constSh Λ U.left M)`, where `pull f Λ` is the sheaf pullback along the induced functor of small étale sites and `constSh` the constant sheaf; `An K n` = $\mathbb{A}^n_K$ defined recursively (`An K 0 = Spec K`, `An K (n+1) = pullback (A1.toSpecK K) (An.toSpecK K n)` with `A1 K = Spec K[X]`), and `An.cpt K n` its compactification by $(\mathbb{P}^1_K)^n$, built from the open chart `A1 K ⟶ P1 K` of the projective line `P1 K = Proj K[X₀, X₁]` by products; for a compactification `c` (an open immersion `c.j : X ⟶ c.Z`, a closed immersion `c.i : c.Z ⟶ c.P`, `c.P` proper over the base), `c.Hc Λ Set.univ F n` is `Abelian.Ext` of degree $n$ from the constant sheaf $\Lambda_{c.P}$ to `(push c.i Λ).obj ((lsh c.j Λ).obj F)` (`lsh j` = the left adjoint of the restriction along the open immersion, i.e. extension by zero; `push` = direct image), and `hcMapU Λ c a n` is its map on a sheaf morphism `a`. `a2Iso K : An K 2 ≅ Spec (CommRingCat.of (MvPolynomial (Fin 2) K))` is the composite of `A¹ ×_K (A¹ ×_K K) ≅ A¹ ×_K A¹`, `pullbackSpecIso` and the algebra isomorphism `K[x, y] ≃ₐ[K] K[X] ⊗[K] K[X]`. `coinvA A F G hG` = `ModuleCat.of Λ (Representation.Coinvariants (EssSurj.fibRep A F G hG))` (Mathlib's module of coinvariants), where `EssSurj.fibRep A F G hG : Representation Λ (Pi1 A F) (stalk Λ G (GenBr.genPt A))` is the Galois action on the stalk of `G` at the geometric point given by a separable closure of the residue field of the generic point `GenBr.genPt A = (⊥ : PrimeSpectrum A)`, factored through the surjective restriction map to `Pi1 A F = maxUnram A F ≃ₐ[F] maxUnram A F` (`maxUnram A F` = the supremum in `AlgebraicClosure F` of the finite Galois subextensions unramified over `A`); `coinvMapA A F hG hG' φ` is the map of coinvariants induced by the generic stalk map of `φ`. The hypotheses `l.Prime`, `(l : K) ≠ 0`, `[Finite Λ]`, `[IsNoetherianRing Λ]` and `((l ^ m : ℕ) : Λ) = 0` encode $\Lambda$ finite and killed by $\ell^m$ with $\ell$ invertible in $K$. The statement is not vacuous: the maps must be surjective for every lisse $G$, e.g. for the constant sheaf $\Lambda$ (with trivial fibre representation) $c_\Lambda$ is a surjection $H^4_c(\mathbb{A}^2_K, \Lambda) \twoheadrightarrow \Lambda$, and they must commute with every morphism of lisse sheaves.
-- source:
--   SGA 4, Exposé XVIII (the trace map; H^{2d}_c of a smooth variety of dimension d); SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2; lemma P13-D2-SURJ of the Ramanujan-Petersson formalization

import Mathlib
import Definitions.hex_68.hex_a9.Def_RPLib_FX_EtPD2B_010
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtH2C
  RamanujanPetersson.EtArithA RamanujanPetersson.EtArtinVan.Lisse RamanujanPetersson.EtPD2B

theorem RamanujanPetersson.EtPD2B.exists_natural_surjective_hc_four_affinePlane_coinvariants
    (K : Type) [Field K] [IsAlgClosed K] (FK : Type) [Field FK] [Algebra (MvPolynomial (Fin 2) K) FK]
    [IsFractionRing (MvPolynomial (Fin 2) K) FK] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
    (l m : ℕ) (hl : l.Prime) (hlK : (l : K) ≠ 0) (hΛ : ((l ^ m : ℕ) : Λ) = 0) :
    ∃ c : ∀ (G : EtSh Λ (Spec (CommRingCat.of (MvPolynomial (Fin 2) K)))) (hG : IsLisse Λ G),
        (An.cpt K 2).Hc Λ Set.univ ((pull (a2Iso K).hom Λ).obj G) 4 →ₗ[Λ]
          coinvA (MvPolynomial (Fin 2) K) FK G hG,
      (∀ (G : EtSh Λ (Spec (CommRingCat.of (MvPolynomial (Fin 2) K)))) (hG : IsLisse Λ G),
        Function.Surjective (c G hG)) ∧
      ∀ (G G' : EtSh Λ (Spec (CommRingCat.of (MvPolynomial (Fin 2) K)))) (hG : IsLisse Λ G)
        (hG' : IsLisse Λ G') (φ : G ⟶ G') (x : (An.cpt K 2).Hc Λ Set.univ ((pull (a2Iso K).hom Λ).obj G) 4),
        c G' hG' (hcMapU Λ (An.cpt K 2) ((pull (a2Iso K).hom Λ).map φ) 4 x) =
          (coinvMapA (MvPolynomial (Fin 2) K) FK hG hG' φ).hom (c G hG x) := by
  sorry
