-- Prove2me | Theorems.hex_44.hex_7c.Thm_WeilConjectures_Etale_nonempty_split_levelZero_of_generic_split
-- name    : WeilConjectures.Etale.nonempty_split_levelZero_of_generic_split
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:21:02.504173+00:00
-- url     : https://prove2.me/theorems/447ce571-5d59-5f34-b7f9-1d5398f2faa8
-- title:
--   A finite étale cover split at the generic point is split at level zero
-- statement:
--   Let $R$ be a henselian local integrally closed domain, $R\{t\}$ the henselization of $R[t]$ at $(\mathfrak m,t)$ (`henselianOrigin R`), $V\subseteq\operatorname{Spec}R$ an open containing the generic point and $V'$ its preimage in $\operatorname{Spec}R\{t\}$, $C$ a finite, finitely presented $R\{t\}$-algebra étale over $V'$, and $F=\operatorname{Frac}R$ (an $R\{t\}$-algebra through $t\mapsto0$). If $F\otimes_{R\{t\}}C\cong F^r$, then $\operatorname{Spec}C\to\operatorname{Spec}R\{t\}$ is finite étale over $V'$, and its restriction to the level-zero subscheme ($t=0$) of $V'$ is isomorphic to the split cover with $r$ sheets.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, Proposition 2.3 and the proof of 2.3.3, pp. 60–61 (PDF pp. 65–66). Stacks Project, chapter Fundamental Groups of Schemes (chapter PDF compiled 2026-07-14), Lemma 11.2 (tag 0BQL), p. 27. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c4.hex_73.Def_WeilConjectures_Etale_FormalCoverTrivializations_CompatibleNilpotentCoverTrivializations

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing Polynomial
open scoped TensorProduct
open WeilConjectures.Etale.FormalCoverTrivializations FiniteFields.Etale
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.nonempty_split_levelZero_of_generic_split
    (R : Type) [CommRing R] [HenselianLocalRing R] [IsDomain R] [IsIntegrallyClosed R]
    (V : TopologicalSpace.Opens (PrimeSpectrum R))
    (hV : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ∈ V)
    (C : Type) [CommRing C] [Algebra (henselianOrigin R) C] [Module.Finite (henselianOrigin R) C]
    [Algebra.FinitePresentation (henselianOrigin R) C]
    (het : ∀ (Q : Ideal C) [hQ : Q.IsPrime],
      (Spec.map (CommRingCat.ofHom (algebraMap (henselianOrigin R) C))) ⟨Q, hQ⟩ ∈
        originalOpen R V → Algebra.IsEtaleAt (henselianOrigin R) Q)
    (F : Type) [Field F] [Algebra R F] [IsFractionRing R F] [Algebra (henselianOrigin R) F]
    [IsScalarTower R (henselianOrigin R) F]
    (hker : henselianPowerIdeal R (0 + 1) ≤ RingHom.ker (algebraMap (henselianOrigin R) F))
    (r : ℕ) (hsplit : Nonempty ((F ⊗[henselianOrigin R] C) ≃ₐ[F] (Fin r → F))) :
    ∃ (_ : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap (henselianOrigin R) C)) ∣_
        originalOpen R V))
      (hE : Etale (Spec.map (CommRingCat.ofHom (algebraMap (henselianOrigin R) C)) ∣_
        originalOpen R V)),
      Nonempty ((smallEtaleBaseChange (pullback.fst (originalOpen R V).ι
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (henselianPowerIdeal R (0 + 1))))))).obj
        (MorphismProperty.Over.mk ⊤ (Spec.map (CommRingCat.ofHom
          (algebraMap (henselianOrigin R) C)) ∣_ originalOpen R V) hE) ≅
        splitObject (originalLevel R V 0) r) := by sorry
