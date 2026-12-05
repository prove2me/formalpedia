-- Prove2me | Theorems.hex_3f.hex_92.Thm_WeilConjectures_Etale_formalPowerSeries_sections_restrict_bijective
-- name    : WeilConjectures.Etale.formalPowerSeries_sections_restrict_bijective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T17:59:55.222774+00:00
-- url     : https://prove2.me/theorems/3f9271ed-4365-5f4a-bd23-36c275b10265
-- title:
--   Hartogs on $\hat U\subseteq\operatorname{Spec}A[[t]]$
-- statement:
--   For a ring $A$ with maximal ideal $\mathfrak m_A$, $A\{t\}$ (Lean `THens A (maximalIdeal A)`) is the henselization of the pair $(A[t],\mathfrak m_A[t]+(t))$. For a local ring $R$, $R\langle t\rangle$ (Lean `henselianOrigin R`) is the henselization of the local ring $R[t]_{(\mathfrak m_R,t)}$; for an open $V\subseteq\operatorname{Spec}R$, $V'$ (Lean `originalOpen R V`) is its preimage in $\operatorname{Spec}R\langle t\rangle$, and the level-zero subscheme of $V'$ (Lean `originalLevel R V 0`) is $V'\cap\{t=0\}$. Let $A$ be a noetherian integrally closed henselian local domain and $V\subseteq\operatorname{Spec}A$ open with complement of codimension $\ge2$. There are a ring isomorphism $c:A\{t\}\cong A\langle t\rangle$ compatible with $A$ and $A[t]$, and a ring isomorphism $e$ from the $t$-adic completion of $A\langle t\rangle$ to $A[[t]]$ compatible with truncations, such that, with $f:A\{t\}\to A[[t]]$ the resulting map and $\hat U\subseteq\operatorname{Spec}A[[t]]$ the preimage of $V$, $f$ is flat, $\hat U$ has complement of codimension $\ge2$, every point whose local ring has dimension $\le1$ lies in $\hat U$, and $\Gamma(\operatorname{Spec}A[[t]],\mathcal O)\to\Gamma(\hat U,\mathcal O)$ is bijective.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, proof of Theorem 7.7 (reductions to $A$ normal; $A\{t\}\otimes_AA'=A'\{t\}$; the $t$-adic completion of $A'\{t\}$ is $A'[[t]]$), p. 77 (PDF p. 93). Stacks Project, chapter Properties of Schemes (chapter PDF compiled 2026-07-14), Lemma 12.5 (tag 0345), p. 16. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 157.4 (tag 031S), Serre's criterion, p. 429. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_11.hex_1f.Def_Polynomial_HenselianPowerQuotientEquivHeavy
import Mathlib
import Definitions.hex_65.hex_77.Def_Polynomial_HenselianPowerSeriesCompletion
import Definitions.hex_83.hex_e6.Def_PrimeSpectrum_CodimensionTwoOpenComplement
import Definitions.hex_1e.hex_d6.Def_WeilConjectures_PoincareDuality_AcycLocalOrigin

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry IsLocalRing
open WeilConjectures.PoincareDuality.AcycLocal

theorem WeilConjectures.Etale.formalPowerSeries_sections_restrict_bijective
    (A : Type) [ringA : CommRing A] [henselianA : HenselianLocalRing A]
    [noetherianA : IsNoetherianRing A] [domainA : IsDomain A]
    [normalA : IsIntegrallyClosed A]
    (V : TopologicalSpace.Opens (PrimeSpectrum A))
    (codimensionV : PrimeSpectrum.ComplementCodimAtLeastTwo V) :
    ∃ (c : THens A (maximalIdeal A) ≃+* Polynomial.henselianOrigin A)
      (e : AdicCompletion (Polynomial.henselianVariableIdeal A)
        (Polynomial.henselianOrigin A) ≃+* PowerSeries A),
      (∀ a : A, c (tBase A (maximalIdeal A) a) =
        algebraMap A (Polynomial.henselianOrigin A) a) ∧
      (∀ r : (Polynomial A), c (algebraMap (Polynomial A) (THens A (maximalIdeal A)) r) =
        algebraMap (Polynomial A) (Polynomial.henselianOrigin A) r) ∧
      (∀ (n : ℕ) (z : AdicCompletion (Polynomial.henselianVariableIdeal A)
          (Polynomial.henselianOrigin A)),
        Polynomial.henselianPowerQuotientEquiv A n
          (Polynomial.henselianCompletionEval A n z) =
        Ideal.Quotient.mk (Polynomial.polynomialPowerIdeal A n)
          (PowerSeries.trunc n (e z))) ∧
      let f : THens A (maximalIdeal A) →+* PowerSeries A :=
        (e.toRingHom.comp (algebraMap (Polynomial.henselianOrigin A)
          (AdicCompletion (Polynomial.henselianVariableIdeal A)
            (Polynomial.henselianOrigin A)))).comp c.toRingHom
      let q : Spec (.of (THens A (maximalIdeal A))) ⟶ Spec (.of A) :=
        Spec.map (CommRingCat.ofHom (tBase A (maximalIdeal A)))
      let p : Spec (.of (PowerSeries A)) ⟶ Spec (.of (THens A (maximalIdeal A))) :=
        Spec.map (CommRingCat.ofHom f)
      f.Flat ∧ PrimeSpectrum.ComplementCodimAtLeastTwo (p ⁻¹ᵁ (q ⁻¹ᵁ V)) ∧
      (∀ x : Spec (.of (PowerSeries A)),
        ringKrullDim ((Spec (.of (PowerSeries A))).presheaf.stalk x) ≤ 1 →
          x ∈ (p ⁻¹ᵁ (q ⁻¹ᵁ V))) ∧
      Function.Bijective ((Spec (.of (PowerSeries A))).presheaf.map
        (homOfLE (show p ⁻¹ᵁ (q ⁻¹ᵁ V) ≤ ⊤ from le_top)).op) := by sorry
