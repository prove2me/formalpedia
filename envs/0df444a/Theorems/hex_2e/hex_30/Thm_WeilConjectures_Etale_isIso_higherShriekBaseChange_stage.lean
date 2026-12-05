-- Prove2me | Theorems.hex_2e.hex_30.Thm_WeilConjectures_Etale_isIso_higherShriekBaseChange_stage
-- name    : WeilConjectures.Etale.isIso_higherShriekBaseChange_stage
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T18:41:00.321215+00:00
-- url     : https://prove2.me/theorems/2e30bbf3-0d17-51ad-b147-954362a5b7c2
-- title:
--   Base change from a stage to the strict henselization
-- statement:
--   An elementary fibration datum $D$ over a ring $B$ consists of a scheme $X$, a morphism $f:X\to\operatorname{Spec}B$ and a finite morphism $\pi:X\to\mathbb P^1_B$ over $\operatorname{Spec}B$. For a geometric point $s:\operatorname{Spec}\Omega\to\operatorname{Spec}B$ ($\Omega$ separably closed), $\mathcal O^{sh}$ is the strict henselization of $B$ at $s$. For a geometric point $s$ of $\operatorname{Spec}B$, $(B_i)_{i\in I_0}$ denotes the rings of a cofinal system of affine étale neighbourhoods of $s$, with $\varphi_i:B\to B_i$ and $\psi_i:B_i\to\mathcal O^{sh}$. For open immersions $j:U\to P$, $j':U'\to P'$, morphisms $p:P\to Y$, $p':P'\to Y'$ and cartesian squares $U'=U\times_PP'$, $P'=P\times_YY'$ (along $v:Y'\to Y$), the base change map $v^*R^qp_*j_!\to R^qp'_*j'_!(\cdot)|_{U'}$ is `higherShriekBaseChange`. For $i\in I_0$, a model $(j',p')$ over $\operatorname{Spec}\mathcal O^{sh}$ with $p'$ quasi-compact and quasi-separated, related to $W_{B_i}\to X_{B_i}\to\operatorname{Spec}B_i$ by cartesian squares along $\operatorname{Spec}\mathcal O^{sh}\to\operatorname{Spec}B_i$, the base change map is an isomorphism in every degree.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 51.5 (tag 03Q6), p. 76. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 51.6 (tag 03Q8): $R^pf_*F$ is the sheaf associated to $V\mapsto H^p(X\times_YV,F)$, p. 76. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ac.hex_d3.Def_WeilConjectures_Etale_HigherShriekBaseChange
import Definitions.hex_c3.hex_a4.Def_WeilConjectures_Etale_RSL_RelStepConclusionAt

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.PoincareDuality.FundSucc WeilConjectures.P1Proper.ElemFib

theorem WeilConjectures.Etale.isIso_higherShriekBaseChange_stage {B : Type} [CommRing B] (D : ElemFibData B)
    {W : Scheme.{0}} (e : W ⟶ D.X) [IsOpenImmersion e] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Spec (.of B)) (i : I₀ s) (q : ℕ) {U' P' : Scheme.{0}} (j' : U' ⟶ P')
    (p' : P' ⟶ Spec (.of (OSh s))) [IsOpenImmersion j'] [QuasiCompact p'] [QuasiSeparated p']
    {i' : P' ⟶ bcP D (RSL.phi s i)} {u' : U' ⟶ bcW D e (RSL.phi s i)}
    (hJ : IsPullback u' j' (bcE D e (RSL.phi s i)) i')
    (hP : IsPullback i' p' (pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s i))))
      (Spec.map (CommRingCat.ofHom ((RSL.coc s).ι.app (Opposite.op i)).hom))) :
    IsIso (higherShriekBaseChange (bcE D e (RSL.phi s i))
      (pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s i)))) j' p' hJ hP q) := by sorry
