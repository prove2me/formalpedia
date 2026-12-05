-- Prove2me | Theorems.hex_33.hex_92.Thm_WeilConjectures_Etale_finiteEtale_isTrivial_of_henselian_origin_isTrivial
-- name    : WeilConjectures.Etale.finiteEtale_isTrivial_of_henselian_origin_isTrivial
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:38:57.51316+00:00
-- url     : https://prove2.me/theorems/33922220-cb5b-59c4-ac07-57ebd67d055e
-- title:
--   Lemma 2.3.4: a finite étale cover of $V'$ trivial at level zero is trivial
-- statement:
--   For a local ring $R$, $R\langle t\rangle$ (Lean `henselianOrigin R`) is the henselization of the local ring $R[t]_{(\mathfrak m_R,t)}$; for an open $V\subseteq\operatorname{Spec}R$, $V'$ (Lean `originalOpen R V`) is its preimage in $\operatorname{Spec}R\langle t\rangle$, and the level-zero subscheme of $V'$ (Lean `originalLevel R V 0`) is $V'\cap\{t=0\}$. `sectionRingMap f` is the ring map $R\to\Gamma(V,\mathcal O)$ of $f:V\to\operatorname{Spec}R$, and `sectionCoverMap f` the morphism $\operatorname{Spec}\Gamma(V,\mathcal O)\to\operatorname{Spec}R$. Let $A$ be a noetherian integrally closed strictly henselian local domain, $V\subseteq\operatorname{Spec}A$ open with complement of codimension $\ge2$, and $\pi:W\to V'$ finite étale whose base change to the level-zero subscheme is isomorphic to the split cover with $r$ sheets. Then $\Gamma(W,\mathcal O)\cong A\langle t\rangle^N$ as $A\langle t\rangle$-algebras for some $N$, and $W\cong\operatorname{Spec}\Gamma(W,\mathcal O)\times_{\operatorname{Spec}A\langle t\rangle}V'$ (cartesian square).
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, Lemma 2.3.4 and its proof, pp. 61–62 (PDF pp. 66–67). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_83.hex_e6.Def_PrimeSpectrum_CodimensionTwoOpenComplement
import Definitions.hex_c4.hex_73.Def_WeilConjectures_Etale_FormalCoverTrivializations_CompatibleNilpotentCoverTrivializations

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale TensorProduct
open WeilConjectures.Etale.FormalCoverTrivializations WeilConjectures.Etale.PuncturedSectionAlgebra

theorem WeilConjectures.Etale.finiteEtale_isTrivial_of_henselian_origin_isTrivial
    (A : Type) [CommRing A] [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)]
    [IsNoetherianRing A] [IsDomain A] [IsIntegrallyClosed A]
    (V : TopologicalSpace.Opens (PrimeSpectrum A))
    (hV : PrimeSpectrum.ComplementCodimAtLeastTwo V)
    {Vprime : Scheme.{0}} (π : Vprime ⟶ (originalOpen A V).toScheme) [IsFinite π] [Etale π]
    (r : ℕ)
    (h0 : Nonempty ((smallEtaleBaseChange (pullback.fst (originalOpen A V).ι
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (Polynomial.henselianPowerIdeal A (0 + 1))))))).obj
        (MorphismProperty.Over.mk ⊤ π inferInstance) ≅ splitObject (originalLevel A V 0) r)) :
    letI : Algebra (Polynomial.henselianOrigin A) Γ(Vprime, ⊤) :=
      (sectionRingMap (π ≫ (originalOpen A V).ι)).toAlgebra
    (∃ N : ℕ, Nonempty (Γ(Vprime, ⊤) ≃ₐ[Polynomial.henselianOrigin A]
      (Fin N → Polynomial.henselianOrigin A))) ∧
      IsPullback Vprime.toSpecΓ π (sectionCoverMap (π ≫ (originalOpen A V).ι))
        (originalOpen A V).ι := by sorry
