-- Prove2me | Theorems.hex_0c.hex_a6.Thm_AlgebraicGeometry_Scheme_nonempty_etale_compactSupport_projectionFormula_natIso_projectiveLineTower
-- name    : AlgebraicGeometry.Scheme.nonempty_etale_compactSupport_projectionFormula_natIso_projectiveLineTower
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-11-28T05:31:06.814772+00:00
-- url     : https://prove2.me/theorems/0ca6b6c4-b3c4-4add-b111-489f500e0512
-- title:
--   Projection formula for étale cohomology with compact supports: $R^q f_! F \otimes L \cong R^q f_!(F \otimes f^* L)$, naturally in $F$, for $L$ with free stalks
-- statement:
--   Let $K$ be an algebraically closed field, let $\ell$ be a prime different from the characteristic of $K$, and let $\Lambda$ be a finite commutative ring with $\ell^m \cdot \Lambda = 0$ for some $m \ge 0$. Let $S$ be a noetherian scheme locally of finite type over $K$. Let $\bar f\colon P = P_n \to S$ be the iterated relative projective line: $P_0 = \mathbb{P}^1_K \times_K S$ and $P_{k+1} = \mathbb{P}^1_K \times_K P_k$, so $P_n \cong (\mathbb{P}^1_K)^{n+1} \times_K S$ and $\bar f$ is proper. Let $X$ be a locally closed subscheme of $P$, presented as an open immersion $j\colon X \to Z$ followed by a closed immersion $i\colon Z \to P$, and let $f = \bar f \circ i \circ j\colon X \to S$. For étale sheaves $F$ of $\Lambda$-modules on $X$ put $R^q f_! F = R^q \bar f_* (i_* j_! F)$, where $j_!$ is extension by zero (the left adjoint of restriction $j^*$). Write $\otimes$ for the tensor product of étale sheaves of $\Lambda$-modules (the sheafification of the sectionwise tensor product over $\Lambda$) and $f^*$ for the inverse image along $f$. Let $L$ be an étale sheaf of $\Lambda$-modules on $S$ whose stalk at every closed point $y$ of $S$ (at the geometric point $\operatorname{Spec} \kappa(y)^{\mathrm{sep}} \to S$) is a free $\Lambda$-module of finite rank. Then for every $q \ge 0$ there is an isomorphism of functors from étale sheaves of $\Lambda$-modules on $X$ to étale sheaves of $\Lambda$-modules on $S$
--
--   $$R^q f_!(-) \otimes L \;\cong\; R^q f_!\big((-) \otimes f^{*} L\big),$$
--
--   that is, isomorphisms $R^q f_! F \otimes L \cong R^q f_!(F \otimes f^* L)$ natural in $F$. This is the projection formula for cohomology with compact supports (SGA 4, Exp. XVII, 5.2.9) in single degrees: since $L$ has flat stalks, the derived tensor products of $R f_! F \otimes^{L} L \cong R f_!(F \otimes^{L} f^* L)$ are the ordinary ones and the isomorphism holds on each cohomology sheaf. It holds for every scheme that embeds as a locally closed subscheme of $(\mathbb{P}^1)^{n+1}_S$ (for example every affine scheme of finite type over an affine $S$, a closed subscheme of $\mathbb{A}^{n+1}_S \subseteq (\mathbb{P}^1)^{n+1}_S$), for all étale sheaves $F$ (no constructibility or torsion condition beyond $\ell^m \Lambda = 0$), and for every $L$ with free stalks at the closed points, for example every locally constant sheaf of free $\Lambda$-modules of finite rank.
--
--   **Formalization Note**: $\mathbb{P}^1_K$ is `Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K)` (grading `MvPolynomial.gradedAlgebra`, a local instance in the preamble) with structure map `π` pinned by `hπ` to `Proj.toSpecZero _ ≫ Spec.map (algebraMap K _)`. The structure map of $S$ is `gS : S ⟶ Spec K`. The tower is `T : ℕ → Σ Y : Scheme, Y ⟶ S` with `T k = ⟨P_k, f_k⟩`, pinned by `hT0 : T 0 = ⟨pullback π gS, pullback.snd π gS⟩` and `hTs : T (k + 1) = ⟨pullback π ((T k).2 ≫ gS), pullback.snd π ((T k).2 ≫ gS) ≫ (T k).2⟩`, so `T` is uniquely determined and $\bar f$ = `(T n).2`; $f$ = `j ≫ i ≫ (T n).2`. Étale sheaves are `CategoryTheory.Sheaf X.smallEtaleTopology (ModuleCat.{0} Λ)`. The functors of small étale sites are pinned by equations: `E`, `Ei`, `Ef` to `MorphismProperty.Over.pullback` along $\bar f$, $i$ and $f$, and `Ej` to `MorphismProperty.Over.map` (composition with the étale map $j$). Then $\bar f_*$, $i_*$ are `sheafPushforwardContinuous` of `E`, `Ei`; $R^q \bar f_*$ is `Functor.rightDerived q` (Mathlib's injective resolutions); $j_!$ is `sheafPullback` of `Ej` (the left adjoint of the restriction, i.e. extension by zero); $f^*$ is `sheafPullback` of `Ef`. The tensor product is Mathlib's `CategoryTheory.Sheaf.monoidalCategory` (a local instance in the preamble: the localisation of the pointwise tensor product of presheaves of $\Lambda$-modules, i.e. sheafification of the sectionwise tensor product; Mathlib supplies the needed `J.W.IsMonoidal` because the small étale site has enough points), and `tensorRight L` is $(-) \otimes L$. The stalk hypothesis `hL` uses Mathlib's point `Scheme.pointSmallEtale` of the geometric point `(Scheme.SpecToEquivOfField (SeparableClosure (S.residueField y)) S).2 ⟨y, algebraMap⟩` (the same points Mathlib uses in `Scheme.isConservativeFamilyOfPoints_pointSmallEtale'`) with its stalk functor `sheafFiber`, and asks `Module.Free` and `Module.Finite` for each closed point $y$. The conclusion is `Nonempty` of an isomorphism between the two composite functors (`⋙`), i.e. a natural isomorphism. The instance arguments (continuity of the four functors for the étale topologies, additivity of $\bar f_*$, existence of the two left adjoints $j_!$ and $f^*$) supply facts that Mathlib does not yet register as instances; they are Prop-valued and true, so they do not weaken the statement. Finiteness of $\Lambda$ is the explicit hypothesis `hΛfin`. The option `backward.isDefEq.respectTransparency.types false` lets Mathlib find `MorphismProperty.HasPullbacksAlong @Etale` for the pullback functors. The statement is not vacuous: $S = \operatorname{Spec} K$, $gS = \mathrm{id}$, the tower defined by the two recursion equations, $X = Z = P$ with $j = i = \mathrm{id}$ satisfy every hypothesis, for every $n$ and $q$, and `hL` holds for example for the constant sheaf $\Lambda$ and for the zero sheaf.
-- source:
--   A. Grothendieck, M. Artin, J.-L. Verdier, SGA 4, Exposé XVII, 5.2.9 (projection formula); P. Deligne, SGA 4 1/2, [Arcata]; J. S. Milne, Étale Cohomology, Chapter VI

import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] MvPolynomial.gradedAlgebra CategoryTheory.Sheaf.monoidalCategory

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

theorem AlgebraicGeometry.Scheme.nonempty_etale_compactSupport_projectionFormula_natIso_projectiveLineTower
    (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] (hΛfin : Finite Λ)
    (l : ℕ) (hl : l.Prime) (hlK : (l : K) ≠ 0) (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)
    (S : Scheme.{0}) [IsNoetherian S] (gS : S ⟶ Spec (.of K)) [LocallyOfFiniteType gS]
    (π : Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K) ⟶ Spec (.of K))
    (hπ : π = Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) K) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial.homogeneousSubmodule (Fin 2) K 0))))
    (T : ℕ → Σ Y : Scheme.{0}, Y ⟶ S)
    (hT0 : T 0 = ⟨pullback π gS, pullback.snd π gS⟩)
    (hTs : ∀ k, T (k + 1) =
      ⟨pullback π ((T k).2 ≫ gS), pullback.snd π ((T k).2 ≫ gS) ≫ (T k).2⟩)
    (n : ℕ) {X Z : Scheme.{0}} (j : X ⟶ Z) [IsOpenImmersion j] (i : Z ⟶ (T n).1) [IsClosedImmersion i]
    (E : S.Etale ⥤ (T n).1.Etale)
    (hE : E = MorphismProperty.Over.pullback (P := @Etale) (Q := ⊤) (T n).2)
    [E.IsContinuous S.smallEtaleTopology (T n).1.smallEtaleTopology]
    [(E.sheafPushforwardContinuous (ModuleCat.{0} Λ) S.smallEtaleTopology
      (T n).1.smallEtaleTopology).Additive]
    (Ei : (T n).1.Etale ⥤ Z.Etale)
    (hEi : Ei = MorphismProperty.Over.pullback (P := @Etale) (Q := ⊤) i)
    [Ei.IsContinuous (T n).1.smallEtaleTopology Z.smallEtaleTopology]
    (Ej : X.Etale ⥤ Z.Etale)
    (hEj : Ej = MorphismProperty.Over.map (P := @Etale) ⊤ (inferInstance : Etale j))
    [Ej.IsContinuous X.smallEtaleTopology Z.smallEtaleTopology]
    [(Ej.sheafPushforwardContinuous (ModuleCat.{0} Λ) X.smallEtaleTopology
      Z.smallEtaleTopology).IsRightAdjoint]
    (Ef : S.Etale ⥤ X.Etale)
    (hEf : Ef = MorphismProperty.Over.pullback (P := @Etale) (Q := ⊤) (j ≫ i ≫ (T n).2))
    [Ef.IsContinuous S.smallEtaleTopology X.smallEtaleTopology]
    [(Ef.sheafPushforwardContinuous (ModuleCat.{0} Λ) S.smallEtaleTopology
      X.smallEtaleTopology).IsRightAdjoint]
    (L : Sheaf S.smallEtaleTopology (ModuleCat.{0} Λ))
    (hL : ∀ y : S, IsClosed ({y} : Set S) →
      Module.Free Λ (((Scheme.pointSmallEtale ((Scheme.SpecToEquivOfField
        (SeparableClosure (S.residueField y)) S).2
          ⟨y, CommRingCat.ofHom (algebraMap (S.residueField y) _)⟩)).sheafFiber
            (A := ModuleCat.{0} Λ)).obj L) ∧
      Module.Finite Λ (((Scheme.pointSmallEtale ((Scheme.SpecToEquivOfField
        (SeparableClosure (S.residueField y)) S).2
          ⟨y, CommRingCat.ofHom (algebraMap (S.residueField y) _)⟩)).sheafFiber
            (A := ModuleCat.{0} Λ)).obj L))
    (q : ℕ) :
    Nonempty
      ((Ej.sheafPullback (ModuleCat.{0} Λ) X.smallEtaleTopology Z.smallEtaleTopology ⋙
          Ei.sheafPushforwardContinuous (ModuleCat.{0} Λ) (T n).1.smallEtaleTopology
            Z.smallEtaleTopology ⋙
          (E.sheafPushforwardContinuous (ModuleCat.{0} Λ) S.smallEtaleTopology
            (T n).1.smallEtaleTopology).rightDerived q) ⋙ tensorRight L ≅
        tensorRight ((Ef.sheafPullback (ModuleCat.{0} Λ) S.smallEtaleTopology
            X.smallEtaleTopology).obj L) ⋙
          Ej.sheafPullback (ModuleCat.{0} Λ) X.smallEtaleTopology Z.smallEtaleTopology ⋙
          Ei.sheafPushforwardContinuous (ModuleCat.{0} Λ) (T n).1.smallEtaleTopology
            Z.smallEtaleTopology ⋙
          (E.sheafPushforwardContinuous (ModuleCat.{0} Λ) S.smallEtaleTopology
            (T n).1.smallEtaleTopology).rightDerived q) := by
  sorry
