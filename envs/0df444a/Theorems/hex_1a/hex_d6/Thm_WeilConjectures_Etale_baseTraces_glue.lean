-- Prove2me | Theorems.hex_1a.hex_d6.Thm_WeilConjectures_Etale_baseTraces_glue
-- name    : WeilConjectures.Etale.baseTraces_glue
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:51:07.328054+00:00
-- url     : https://prove2.me/theorems/1ad68e02-b87b-56ba-a6cb-b61de75cb005
-- title:
--   Gluing base traces given on a covering class of open immersions
-- statement:
--   Let $\mathcal B$ be a class of open immersions into $U$, stable under open precomposition and covering $U$, and $T_\iota:H^{2d}(P,j_!\iota_!\Lambda_\nu)\to\Lambda_\nu$ base traces compatible with the transitions and the levels. There is a family $\operatorname{tr}_a$ for all étale $a:V\to U$, compatible with transitions and levels, with $\operatorname{tr}_\iota=T_\iota$ for $\iota\in\mathcal B$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, Lemma 2.2, p. 355–356; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.9 c), pp. 359–360 ("il existe alors un et un seul morphisme Tr_f rendant commutatif le diagramme"); Freitag–Kiehl, Étale Cohomology and the Weil Conjecture (Springer 1988), Chapter II, 1.11, pp. 142–143. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1c.hex_d1.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorDefs

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim
open WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.TraceFormula.Assembly (iotaLam)
variable (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0)
  {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of K)) [IsProper p]
  (hproj : WeilConjectures.TraceFormula.Additivity.LocallyProjective K p) (d : ℕ) [SmoothOfRelativeDimension d (j ≫ p)]
include hℓ hproj
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.baseTraces_glue (B : ∀ ⦃W : Scheme.{0}⦄, (W ⟶ U) → Prop)
    (T : ∀ ⦃W : Scheme.{0}⦄ (ι : W ⟶ U) [IsOpenImmersion ι], B ι → ∀ ν : ℕ,
      (compactH j (2 * d)).obj ((shriek ι).obj (const W (Lam.{0} ℓ ν))) ⟶ Lam.{0} ℓ ν)
    (hBs : ∀ ⦃W W' : Scheme.{0}⦄ (ι : W ⟶ U) (b : W' ⟶ W) [IsOpenImmersion ι] [IsOpenImmersion b],
      B ι → B (b ≫ ι))
    (hT : ∀ ⦃W W' : Scheme.{0}⦄ (ι : W ⟶ U) [IsOpenImmersion ι] (hι : B ι) (b : W' ⟶ W) [IsOpenImmersion b]
      (ν : ℕ), (compactH j (2 * d)).map (genTransition ι b (Lam.{0} ℓ ν)) ≫ T ι hι ν = T (b ≫ ι) (hBs ι b hι) ν)
    (hTl : ∀ ⦃W : Scheme.{0}⦄ (ι : W ⟶ U) [IsOpenImmersion ι] (hι : B ι) (ν : ℕ),
      (compactH j (2 * d)).map ((shriek ι).map ((Const W).map (iotaLam.{0} ℓ ν))) ≫ T ι hι (ν + 1) =
        T ι hι ν ≫ iotaLam.{0} ℓ ν)
    (hBc : ∀ x : U, ∃ (W : Scheme.{0}) (ι : W ⟶ U), IsOpenImmersion ι ∧ B ι ∧ x ∈ Set.range ι.base) :
    ∃ tr : ∀ {V : Scheme.{0}} (a : V ⟶ U) [Etale a] (ν : ℕ),
        (compactH j (2 * d)).obj ((shriek a).obj (const V (Lam.{0} ℓ ν))) ⟶ Lam.{0} ℓ ν,
      (∀ {W V : Scheme.{0}} (a : V ⟶ U) [Etale a] (b : W ⟶ V) [Etale b] (ν : ℕ),
        (compactH j (2 * d)).map (genTransition a b (Lam.{0} ℓ ν)) ≫ tr a ν = tr (b ≫ a) ν) ∧
      (∀ {V : Scheme.{0}} (a : V ⟶ U) [Etale a] (ν : ℕ),
        (compactH j (2 * d)).map ((shriek a).map ((Const V).map (iotaLam.{0} ℓ ν))) ≫ tr a (ν + 1) =
          tr a ν ≫ iotaLam.{0} ℓ ν) ∧
      (∀ ⦃W : Scheme.{0}⦄ (ι : W ⟶ U) [IsOpenImmersion ι] (hι : B ι) (ν : ℕ), tr ι ν = T ι hι ν) := by sorry
