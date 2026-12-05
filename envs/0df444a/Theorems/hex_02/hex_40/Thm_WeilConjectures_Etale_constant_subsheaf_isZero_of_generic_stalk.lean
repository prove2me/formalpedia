-- Prove2me | Theorems.hex_02.hex_40.Thm_WeilConjectures_Etale_constant_subsheaf_isZero_of_generic_stalk
-- name    : WeilConjectures.Etale.constant_subsheaf_isZero_of_generic_stalk
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:21.693191+00:00
-- url     : https://prove2.me/theorems/0240471f-18c0-5a81-a29e-978a0c3699db
-- title:
--   A subsheaf of a constant sheaf on a curve with normal reduction is zero if its generic stalk is
-- statement:
--   Let $Y$ be locally Noetherian and irreducible with $Y_{\mathrm{red}}$ normal, $n\in\mathbb N$, $\Omega$ separably closed and $\bar\eta:\operatorname{Spec}\Omega\to Y$ a geometric point over the generic point. Every subsheaf $G\subset(\mathbb Z/n)_Y$ of abelian étale sheaves with $G_{\bar\eta}=0$ is zero.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 59.45.4 (tag 03SI), p. 67; Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Remark 59.23.2 (tag 03P5), p. 27; Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Remark 59.29.8 (tag 04FN), p. 36; Stacks Project, chapter Étale Morphisms of Schemes (chapter PDF compiled 2026-07-14), Proposition 41.19.7 (tag 025P), p. 21; Stacks Project, chapter Properties of Schemes (chapter PDF compiled 2026-07-14), Lemma 28.7.7 (tag 033N), p. 10. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_54.hex_c8.Def_WeilConjectures_Etale_RootsOfUnity

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.Etale.constant_subsheaf_isZero_of_generic_stalk
    (Y : Scheme.{0}) [instNoetherian : IsLocallyNoetherian Y]
    [instIrreducible : IrreducibleSpace Y]
    (hNormal : ∀ x : Y.nilradical.subscheme,
      IsDomain (Y.nilradical.subscheme.presheaf.stalk x) ∧
        IsIntegrallyClosed (Y.nilradical.subscheme.presheaf.stalk x))
    (n : ℕ) (Ω : Type) [instField : Field Ω]
    [instSepClosed : IsSepClosed Ω] (η : Spec (CommRingCat.of Ω) ⟶ Y)
    (hη : η (default : Spec (CommRingCat.of Ω)) = genericPoint Y)
    (G : SmallEtaleAbelianSheaf Y) (i : G ⟶ constZN Y n) [instMono : Mono i]
    (hG : IsZero ((Scheme.pointSmallEtale η).sheafFiber.obj G)) : IsZero G := by sorry
