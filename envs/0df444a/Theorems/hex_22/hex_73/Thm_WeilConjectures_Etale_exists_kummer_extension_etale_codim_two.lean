-- Prove2me | Theorems.hex_22.hex_73.Thm_WeilConjectures_Etale_exists_kummer_extension_etale_codim_two
-- name    : WeilConjectures.Etale.exists_kummer_extension_etale_codim_two
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:11:56.446185+00:00
-- url     : https://prove2.me/theorems/227370f0-3acb-5046-9e08-26e946a5b9a1
-- title:
--   After a Kummer extension, the normalization is étale off codimension two
-- statement:
--   For a ring $A$ with maximal ideal $\mathfrak m_A$, $A\{t\}$ (Lean `THens A (maximalIdeal A)`) is the henselization of the pair $(A[t],\mathfrak m_A[t]+(t))$. Let $A$ be a noetherian integrally closed strictly henselian local domain with fraction field $F$, $B_F$ the localization of $A\{t\}$ at the nonzero elements of $A$, $E$ a domain finite étale over $B_F$ (and an $A\{t\}$-algebra compatibly), $K=\operatorname{Frac}B_F$ and $L=\operatorname{Frac}E$, with $L/K$ finite Galois of degree $m$ invertible in $A$. There are a finite separable extension $F_2/F$ and the integral closure $A_2$ of $A$ in $F_2$ such that: $A_2$ is finite over $A$, a noetherian integrally closed domain, henselian local with separably closed residue field; $A\{t\}\otimes_AA_2$ is a noetherian integrally closed domain; the integral closure $C_2$ of $A\{t\}\otimes_AA_2$ in $(A\{t\}\otimes_AA_2)\otimes_{A\{t\}}E$ is finite over it; and there is an open $V\subseteq\operatorname{Spec}A_2$ with complement of codimension $\ge2$ such that $C_2$ is étale over $A\{t\}\otimes_AA_2$ at every prime lying over a point of $V$.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, 2.3.3, reductions a)–e) in the proof of Proposition 2.3, pp. 60–61 (PDF pp. 65–66). P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, Lemma 2.3.2 (special case of Abhyankar's lemma) and its proof, pp. 60–61 (PDF pp. 65–66). Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 36.11 (tag 0307): integral closure commutes with localization, p. 77. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 161.8 (tag 032L), p. 442. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_83.hex_e6.Def_PrimeSpectrum_CodimensionTwoOpenComplement
import Definitions.hex_1e.hex_d6.Def_WeilConjectures_PoincareDuality_AcycLocalOrigin

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial IsLocalRing
open scoped TensorProduct nonZeroDivisors
open WeilConjectures.PoincareDuality.AcycLocal

theorem WeilConjectures.Etale.exists_kummer_extension_etale_codim_two
    (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [HenselianLocalRing A] [IsSepClosed (ResidueField A)]
    (F : Type) [Field F] [Algebra A F] [IsFractionRing A F]
    (BF : Type) [CommRing BF] [Algebra (THens A (maximalIdeal A)) BF]
    [IsLocalization (A⁰.map (tBase A (maximalIdeal A))) BF]
    (E : Type) [CommRing E] [IsDomain E] [Algebra BF E] [Module.Finite BF E] [Algebra.Etale BF E]
    [Algebra (THens A (maximalIdeal A)) E] [IsScalarTower (THens A (maximalIdeal A)) BF E]
    (K L : Type) [Field K] [Field L] [Algebra BF K] [IsFractionRing BF K] [Algebra E L]
    [IsFractionRing E L] [Algebra K L] [Algebra BF L] [IsScalarTower BF K L] [IsScalarTower BF E L]
    [IsGalois K L] [FiniteDimensional K L] (hm : IsUnit ((Module.finrank K L : ℕ) : A)) :
    letI : Algebra A (THens A (maximalIdeal A)) := (tBase A (maximalIdeal A)).toAlgebra
    ∃ (F₂ : Type) (_ : Field F₂) (_ : Algebra F F₂) (_ : Algebra A F₂)
      (_ : IsScalarTower A F F₂), FiniteDimensional F F₂ ∧ Algebra.IsSeparable F F₂ ∧
    ∃ (A₂ : Type) (_ : CommRing A₂) (_ : Algebra A A₂) (_ : Algebra A₂ F₂)
      (_ : IsScalarTower A A₂ F₂) (_ : IsIntegralClosure A₂ A F₂),
      Module.Finite A A₂ ∧ IsNoetherianRing A₂ ∧ IsIntegrallyClosed A₂ ∧ IsDomain A₂ ∧
      (∃ h : HenselianLocalRing A₂, letI := h; IsSepClosed (ResidueField A₂)) ∧
      IsDomain (THens A (maximalIdeal A) ⊗[A] A₂) ∧
      IsNoetherianRing (THens A (maximalIdeal A) ⊗[A] A₂) ∧
      IsIntegrallyClosed (THens A (maximalIdeal A) ⊗[A] A₂) ∧
      Module.Finite (THens A (maximalIdeal A) ⊗[A] A₂)
        (integralClosure (THens A (maximalIdeal A) ⊗[A] A₂)
          ((THens A (maximalIdeal A) ⊗[A] A₂) ⊗[THens A (maximalIdeal A)] E)) ∧
      ∃ V : TopologicalSpace.Opens (PrimeSpectrum A₂), PrimeSpectrum.ComplementCodimAtLeastTwo V ∧
        ∀ (Q : Ideal (integralClosure (THens A (maximalIdeal A) ⊗[A] A₂)
            ((THens A (maximalIdeal A) ⊗[A] A₂) ⊗[THens A (maximalIdeal A)] E))) [Q.IsPrime],
          (⟨Q.comap ((algebraMap (THens A (maximalIdeal A) ⊗[A] A₂)
              (integralClosure (THens A (maximalIdeal A) ⊗[A] A₂)
                ((THens A (maximalIdeal A) ⊗[A] A₂) ⊗[THens A (maximalIdeal A)] E))).comp
              (Algebra.TensorProduct.includeRight (R := A) (A := THens A (maximalIdeal A))
                (B := A₂)).toRingHom), Ideal.comap_isPrime _ Q⟩ : PrimeSpectrum A₂) ∈ V →
          Algebra.IsEtaleAt (THens A (maximalIdeal A) ⊗[A] A₂) Q := by sorry
