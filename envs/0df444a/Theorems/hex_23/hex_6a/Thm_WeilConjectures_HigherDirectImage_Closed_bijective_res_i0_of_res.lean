-- Prove2me | Theorems.hex_23.hex_6a.Thm_WeilConjectures_HigherDirectImage_Closed_bijective_res_i0_of_res
-- name    : WeilConjectures.HigherDirectImage.Closed.bijective_res_i0_of_res
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:00:15.368179+00:00
-- url     : https://prove2.me/theorems/236ad4fe-cd3a-5bcd-8f6d-637317df38ff
-- title:
--   Bijective restriction to the closed fibre of an elementary fibration
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An elementary fibration over $A$ (Lean `ElemFibData A`) is a scheme $X$ with $f:X\to\operatorname{Spec}A$ and a finite morphism $\pi:X\to\mathbb P^1_A$ with $f=p\circ\pi$; $X_O=X\times_AO^{sh}$, with $p_O:X_O\to X$ and $\pi_O:X_O\to\mathbb P^1_{O^{sh}}$, and $X_0=X_O\times_{\mathbb P^1_{O^{sh}}}\mathbb P^1_\kappa$, with $i_0:X_0\to X_O$. For a sheaf $G$ on $X_O$, if the restriction $H^q(\mathbb P^1_{O^{sh}},\pi_{O*}G)\to H^q(\mathbb P^1_\kappa,i^*\pi_{O*}G)$ is bijective, then so is $H^q(X_O,G)\to H^q(X_0,i_0^*G)$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 55.3 (tag 0959), p. 84. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 55.2 (tag 03QP), p. 83. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2b.hex_f0.Def_WeilConjectures_P1Proper_ElemFib

open WeilConjectures
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.ElemFib WeilConjectures.Etale.GabberAffine WeilConjectures.Etale.ProperBaseChangeP1
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [CommRing A] (D : ElemFibData A)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))

theorem WeilConjectures.HigherDirectImage.Closed.bijective_res_i0_of_res (q : ℕ) (G : SmallEtaleAbelianSheaf (XO D s))
    (hres : Function.Bijective (res (iP1 (mSh s)) ((smallEtalePushforward (πO D s)).obj G) q)) :
    Function.Bijective (res (i0 D s) G q) := by sorry
