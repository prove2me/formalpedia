-- Prove2me | Theorems.hex_26.hex_35.Thm_WeilConjectures_Etale_baseTrace_glue_at
-- name    : WeilConjectures.Etale.baseTrace_glue_at
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:51:07.465816+00:00
-- url     : https://prove2.me/theorems/26350411-f9f1-5d0a-a214-48bff10fd006
-- title:
--   Gluing base traces at one étale object
-- statement:
--   In the setting of `baseTraces_glue`, for an étale $V$ over $U$ and an abelian group $A$, given base maps $T_\iota$ into $A$, there is a unique $\tau:H^{2d}(P,j_!V_!(\mathbb Z/\ell^{\nu+1}))\to A$ such that $H(\texttt{genArrow }f)\circ\tau=H(\texttt{genArrow }g)\circ T_\iota$ for all $f:Q\to V$ and $g:Q\to\iota$ with $\iota\in\mathcal B$.
--   For an étale $Q\to X$, $G(Q)=Q_!(\mathbb Z/N)$ (`genSheaf Q N`) has the canonical section `eSec Q N`; for $f:Q\to R$ over $X$, `genArrow f N` $:G(Q)\to G(R)$ is the map sending the canonical section of $Q$ to the restriction of that of $R$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, Lemma 2.2, p. 355–356; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.9 c), pp. 359–360; Freitag–Kiehl, Étale Cohomology and the Weil Conjecture (Springer 1988), Chapter II, 1.11, pp. 142–143. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8b.hex_7f.Def_WeilConjectures_Etale_GenArrow
import Definitions.hex_ee.hex_2f.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorTransitionSection

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim
open WeilConjectures.PoincareDuality.TraceFK
variable (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0)
  {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of K)) [IsProper p]
  (hproj : WeilConjectures.TraceFormula.Additivity.LocallyProjective K p) (d : ℕ) [SmoothOfRelativeDimension d (j ≫ p)]
  (ν : ℕ)
include hℓ hproj
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.baseTrace_glue_at {A : Ab.{1}} (B : ∀ ⦃W : Scheme.{0}⦄, (W ⟶ U) → Prop)
    (T : ∀ ⦃W : Scheme.{0}⦄ (ι : W ⟶ U) [IsOpenImmersion ι], B ι →
      ((compactH j (2 * d)).obj (genSheaf (Scheme.Etale.mk ι) (ℓ ^ (ν + 1))) ⟶ A))
    (hBs : ∀ ⦃W W' : Scheme.{0}⦄ (ι : W ⟶ U) (b : W' ⟶ W) [IsOpenImmersion ι] [IsOpenImmersion b],
      B ι → B (b ≫ ι))
    (hT : ∀ ⦃W W' : Scheme.{0}⦄ (ι : W ⟶ U) [IsOpenImmersion ι] (hι : B ι) (b : W' ⟶ W) [IsOpenImmersion b],
      (compactH j (2 * d)).map (genArrow (genTransitionSiteArrow ι b) (ℓ ^ (ν + 1))) ≫ T ι hι =
        T (b ≫ ι) (hBs ι b hι))
    (hBc : ∀ x : U, ∃ (W : Scheme.{0}) (ι : W ⟶ U), IsOpenImmersion ι ∧ B ι ∧ x ∈ Set.range ι.base)
    (V : U.Etale) :
    ∃! τ : (compactH j (2 * d)).obj (genSheaf V (ℓ ^ (ν + 1))) ⟶ A,
      ∀ (Q : U.Etale) ⦃W : Scheme.{0}⦄ (ι : W ⟶ U) [IsOpenImmersion ι] (hι : B ι) (f : Q ⟶ V)
        (g : Q ⟶ Scheme.Etale.mk ι),
        (compactH j (2 * d)).map (genArrow f (ℓ ^ (ν + 1))) ≫ τ =
          (compactH j (2 * d)).map (genArrow g (ℓ ^ (ν + 1))) ≫ T ι hι := by sorry
