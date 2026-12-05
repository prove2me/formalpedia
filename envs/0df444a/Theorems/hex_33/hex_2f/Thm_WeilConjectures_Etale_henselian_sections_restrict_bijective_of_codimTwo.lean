-- Prove2me | Theorems.hex_33.hex_2f.Thm_WeilConjectures_Etale_henselian_sections_restrict_bijective_of_codimTwo
-- name    : WeilConjectures.Etale.henselian_sections_restrict_bijective_of_codimTwo
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T08:59:54.051867+00:00
-- url     : https://prove2.me/theorems/332fb83f-79ac-5a60-ae87-cd15b3dd6715
-- title:
--   $H^0(V)=A$, $H^0(U)=A\{t\}$, $H^0(U_\nu)=A\{t\}/t^{\nu+1}$
-- statement:
--   For a ring $A$ with maximal ideal $\mathfrak m_A$, $A\{t\}$ (Lean `THens A (maximalIdeal A)`) is the henselization of the pair $(A[t],\mathfrak m_A[t]+(t))$. For a local ring $R$, $R\langle t\rangle$ (Lean `henselianOrigin R`) is the henselization of the local ring $R[t]_{(\mathfrak m_R,t)}$. Let $A$ be a noetherian integrally closed henselian local domain and $V$ open with complement of codimension $\ge2$. Then restriction to $V$ is bijective on global sections of $\operatorname{Spec}A$ (and $A\to\Gamma(V,\mathcal O)$ is bijective); the same holds for $A\{t\}$ and the preimage $U$ of $V$; and for every $\nu$, restriction from $\operatorname{Spec}(A\langle t\rangle/(t^{\nu+1}))$ to the preimage of $V$ is bijective on global sections.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, proof of Theorem 7.7 b) ($H^0(U,\mathcal O)=A\{t\}$, $H^0(V,\mathcal O)=A$, $H^0(U_\nu,\mathcal O)=A\{t\}/t^{\nu+1}A\{t\}$, a free $A$-module), p. 79 (PDF p. 95). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_31.hex_17.Def_Polynomial_HenselianPolynomialTruncation
import Definitions.hex_83.hex_e6.Def_PrimeSpectrum_CodimensionTwoOpenComplement
import Definitions.hex_1e.hex_d6.Def_WeilConjectures_PoincareDuality_AcycLocalOrigin

set_option autoImplicit false
open WeilConjectures WeilConjectures.PoincareDuality
open CategoryTheory AlgebraicGeometry
open WeilConjectures.PoincareDuality.AcycLocal

theorem WeilConjectures.Etale.henselian_sections_restrict_bijective_of_codimTwo
    (A : Type) [CommRing A] [HenselianLocalRing A] [IsNoetherianRing A] [IsDomain A]
    [IsIntegrallyClosed A] (V : TopologicalSpace.Opens (PrimeSpectrum A))
    (hV : PrimeSpectrum.ComplementCodimAtLeastTwo V) :
    (Function.Bijective ((Spec (.of A)).presheaf.map
        (homOfLE (show (V : (Spec (.of A)).Opens) ≤ ⊤ from le_top)).op) ∧
      Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
        (Spec (.of A)).presheaf.map
          (homOfLE (show (V : (Spec (.of A)).Opens) ≤ ⊤ from le_top)).op)) ∧
    (let B := THens A (IsLocalRing.maximalIdeal A)
      let q : Spec (.of B) ⟶ Spec (.of A) :=
        Spec.map (CommRingCat.ofHom (tBase A (IsLocalRing.maximalIdeal A)))
      Function.Bijective ((Spec (.of B)).presheaf.map
          (homOfLE (show q ⁻¹ᵁ V ≤ ⊤ from le_top)).op) ∧
        Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫
          (Spec (.of B)).presheaf.map (homOfLE (show q ⁻¹ᵁ V ≤ ⊤ from le_top)).op)) ∧
    ∀ ν : ℕ, Function.Bijective ((Spec (.of (Polynomial.henselianTruncationRing A ν))).presheaf.map
      (homOfLE (show (Spec.map (CommRingCat.ofHom
          (algebraMap A (Polynomial.henselianTruncationRing A ν)))) ⁻¹ᵁ
            (V : (Spec (.of A)).Opens) ≤ ⊤ from le_top)).op) := by sorry
