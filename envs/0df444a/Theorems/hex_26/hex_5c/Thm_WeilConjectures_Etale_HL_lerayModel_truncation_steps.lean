-- Prove2me | Theorems.hex_26.hex_5c.Thm_WeilConjectures_Etale_HL_lerayModel_truncation_steps
-- name    : WeilConjectures.Etale.HL.lerayModel_truncation_steps
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T18:39:17.494555+00:00
-- url     : https://prove2.me/theorems/265c5c4c-9b90-5d6d-8ad2-605f69ca5df1
-- title:
--   The truncation steps of the Leray model
-- statement:
--   For a scheme $Y$ and $r\in\mathbb N$, $H^r(Y,-)=\operatorname{Hom}_{D(Y_{\mathrm{et}})}(\mathbb Z[-r],-)$ on the derived category. Let $K$ be algebraically closed with $\ell\neq 0$ in $K$, $B$ a finitely generated $K$-algebra, an elementary fibration datum over $B$ ($X$, $f:X\to\operatorname{Spec}B$, finite $\pi:X\to\mathbb P^1_B$) with an open immersion $e:W\to X$, and a proper $\bar S$ over $K$ with a closed immersion $i_S:Z_S\to\bar S$ and an isomorphism $e_S:\operatorname{Spec}B\cong\bar S\setminus Z_S$; write $\bar\jmath_S:\operatorname{Spec}B\to\bar S$ for the resulting open immersion. The Leray model is $E=\bar\jmath_{S!}\circ Rf_!:\mathrm{Ab}(W_{\mathrm{et}})\to D(\bar S_{\mathrm{et}})$, with $Rf_!=Rf_*e_!$ on $D^+$.
--
--   For $\psi:F\to G$ between sheaves on $W$ killed by a power of $\ell$ and $r\in\mathbb N$: if $H^p(\bar S,\bar\jmath_{S!}R^2f_!\psi)=0$ for $p+2=r$, then $H^r$ of $\tau_{>1}\tau_{>0}E(\psi)$ is zero; if $H^p(\bar S,\bar\jmath_{S!}R^1f_!\psi)=0$ for $p+1=r$, then $H^r$ of $\tau_{\le1}\tau_{>0}E(\psi)$ is zero; and if $H^r(\bar S,\bar\jmath_{S!}R^0f_!\psi)=0$, then $H^r$ of $\tau_{\le0}E(\psi)$ is zero.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, induction through the Leray spectral sequence $H^p(S,R^qf_!)\Rightarrow H^{p+q}_c$, p. 148 (PDF p. 164). Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Remark 12.4 (tag 08J5), p. 42. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_9c.hex_aa.Def_WeilConjectures_LerayModelTruncationStepsDefs

attribute [local instance] hlTShriekExact

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.P1Proper.ElemFib
open WeilConjectures.PoincareDuality.FundSucc (hcLerayH)
open WeilConjectures.TraceFormula.Additivity (mapPlus)
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.Etale.HL.lerayModel_truncation_steps (ℓ : ℕ) {K : Type} [Field K]
    [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0) {B : Type} [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] (D : ElemFibData B) {W : Scheme.{0}} (e : W ⟶ D.X)
    [IsOpenImmersion e] {Sb Zs : Scheme.{0}} (iS : Zs ⟶ Sb) [IsClosedImmersion iS]
    (eS : Spec (.of B) ⟶ (openCompl iS).toScheme) [IsIso eS] :
    let E : SmallEtaleAbelianSheaf W ⥤ DerivedCategory (SmallEtaleAbelianSheaf Sb) :=
      DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf W) 0 ⋙
        FundSucc.LC.lerayShriekAb e D.f ⋙ mapPlus (shriek (eS ≫ jCompl iS)) ⋙
          DerivedCategory.Plus.ι
    ∀ {F G : SmallEtaleAbelianSheaf W} (ψ : F ⟶ G), (∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) →
      (∃ N : ℕ, (ℓ ^ N) • 𝟙 G = 0) → ∀ r : ℕ,
        ((∀ p, p + 2 = r → hcMap iS ((shriek eS).map ((RfShriek.higher e D.f 2).map ψ)) p = 0) →
          (hcLerayH Sb r).map ((DerivedCategory.TStructure.t.truncGT 1).map
            ((DerivedCategory.TStructure.t.truncGT 0).map (E.map ψ))) = 0) ∧
        ((∀ p, p + 1 = r → hcMap iS ((shriek eS).map ((RfShriek.higher e D.f 1).map ψ)) p = 0) →
          (hcLerayH Sb r).map ((DerivedCategory.TStructure.t.truncLE 1).map
            ((DerivedCategory.TStructure.t.truncGT 0).map (E.map ψ))) = 0) ∧
        ((∀ p, p + 0 = r → hcMap iS ((shriek eS).map ((RfShriek.higher e D.f 0).map ψ)) p = 0) →
          (hcLerayH Sb r).map ((DerivedCategory.TStructure.t.truncLE 0).map (E.map ψ)) = 0) := by sorry
