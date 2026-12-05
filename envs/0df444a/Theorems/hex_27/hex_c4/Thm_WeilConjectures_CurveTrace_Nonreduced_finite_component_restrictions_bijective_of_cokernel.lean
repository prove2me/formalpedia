-- Prove2me | Theorems.hex_27.hex_c4.Thm_WeilConjectures_CurveTrace_Nonreduced_finite_component_restrictions_bijective_of_cokernel
-- name    : WeilConjectures.CurveTrace.Nonreduced.finite_component_restrictions_bijective_of_cokernel
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T17:59:46.473844+00:00
-- url     : https://prove2.me/theorems/27c4d5ce-9577-5c46-867c-110deedf3b43
-- title:
--   Restriction to finitely many finite covers is bijective in degree two when the cokernel has no $H^1$, $H^2$
-- statement:
--   Let $a_i:Z_i\to Y$ ($i$ in a finite type $I$) be finite, $F$ a sheaf on $Y$, $G_i$ sheaves on $Z_i$ and $\beta_i:F\to a_{i*}G_i$ such that $(\beta_i)_i:F\to\bigoplus_ia_{i*}G_i$ is a monomorphism whose cokernel has vanishing $H^1$ and $H^2$. Then the map $H^2(Y,F)\to\prod_iH^2(Z_i,G_i)$, $x\mapsto(a_i^*x)_i$ through $\beta_i$ (`pullbackCoeff`), is bijective.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 59.55.2 (tag 03QP), p. 83. Long exact cohomology sequence. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_3d.hex_df.Def_WeilConjectures_Etale_PullbackCoeff
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers

open WeilConjectures
set_option autoImplicit false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.CurveTrace.Nonreduced.finite_component_restrictions_bijective_of_cokernel
    {Y : Scheme.{0}} {I : Type} [Fintype I] {Z : I → Scheme.{0}}
    (a : ∀ i, Z i ⟶ Y) [hfin : ∀ i, IsFinite (a i)]
    (F : SmallEtaleAbelianSheaf Y) (G : ∀ i, SmallEtaleAbelianSheaf (Z i))
    (β : ∀ i, F ⟶ (smallEtalePushforward (a i)).obj (G i))
    [hmono : Mono (biproduct.lift β)]
    (h₁ : Subsingleton ((cokernel (biproduct.lift β)).H 1))
    (h₂ : Subsingleton ((cokernel (biproduct.lift β)).H 2)) :
    Function.Bijective (fun (x : F.H 2) i => pullbackCoeff (a i) (β i) 2 x) := by sorry
