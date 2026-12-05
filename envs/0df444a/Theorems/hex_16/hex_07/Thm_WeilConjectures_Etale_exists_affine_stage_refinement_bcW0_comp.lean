-- Prove2me | Theorems.hex_16.hex_07.Thm_WeilConjectures_Etale_exists_affine_stage_refinement_bcW0_comp
-- name    : WeilConjectures.Etale.exists_affine_stage_refinement_bcW0_comp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T18:40:55.680888+00:00
-- url     : https://prove2.me/theorems/1607c199-eea1-5c60-9b63-660c60ed5533
-- title:
--   An étale neighbourhood over the strict henselization is refined by one from a stage (with compatibilities)
-- statement:
--   An elementary fibration datum $D$ over a ring $B$ consists of a scheme $X$, a morphism $f:X\to\operatorname{Spec}B$ and a finite morphism $\pi:X\to\mathbb P^1_B$ over $\operatorname{Spec}B$. For a geometric point $s:\operatorname{Spec}\Omega\to\operatorname{Spec}B$ ($\Omega$ separably closed), $\mathcal O^{sh}$ is the strict henselization of $B$ at $s$. For a geometric point $s$ of $\operatorname{Spec}B$, $(B_i)_{i\in I_0}$ denotes the rings of a cofinal system of affine étale neighbourhoods of $s$, with $\varphi_i:B\to B_i$ and $\psi_i:B_i\to\mathcal O^{sh}$.
--
--   Let $e:W\to X$, $j_0:W_0\to W$ étale with $W_0$ affine, $j:U\to W_{0,\mathcal O^{sh}}$ étale and $u\in U$. There are $l\in I_0$ and maps $X_{\mathcal O^{sh}}\to X_{B_l}$, $W_{\mathcal O^{sh}}\to W_{B_l}$, $i_{W_0}:W_{0,\mathcal O^{sh}}\to W_{0,B_l}$ forming cartesian squares over $\operatorname{Spec}\mathcal O^{sh}\to\operatorname{Spec}B_l$ and compatible with the projections to $X$, $W$ and $W_0$, with $\operatorname{Spec}(B\to\mathcal O^{sh})=\operatorname{Spec}\varphi_l\circ\operatorname{Spec}\psi_l$, together with an affine $V$, an étale $g:V\to W_{0,B_l}$ and $r:V\times_{W_{0,B_l}}W_{0,\mathcal O^{sh}}\to U$ with $j\circ r$ the projection and $u$ in the image of $r$.
-- source:
--   Stacks Project, chapter Limits of Schemes (chapter PDF compiled 2026-07-14), Lemma 8.10 (tag 07RP), p. 21. Stacks Project, chapter Limits of Schemes (chapter PDF compiled 2026-07-14), Lemma 4.11 (tag 01Z4), p. 6. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Definition 33.2 (tag 03PS), the strict henselization as a colimit over étale neighbourhoods, p. 45. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c3.hex_a4.Def_WeilConjectures_Etale_RSL_RelStepConclusionAt

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk
open WeilConjectures.PoincareDuality.FundSucc WeilConjectures.P1Proper.ElemFib

theorem WeilConjectures.Etale.exists_affine_stage_refinement_bcW0_comp {B : Type} [CommRing B] (D : ElemFibData B)
    {W : Scheme.{0}} (e : W ⟶ D.X) {W₀ : Scheme.{0}} [IsAffine W₀] (j₀ : W₀ ⟶ W) [Etale j₀]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of B))
    {U : Scheme.{0}} (j : U ⟶ bcW₀ D e j₀ (algebraMap B (OSh s))) [Etale j] (u : U) :
    let φ := algebraMap B (OSh s)
    ∃ (l : I₀ s) (iP : bcP D φ ⟶ bcP D (RSL.phi s l))
      (iW : bcW D e φ ⟶ bcW D e (RSL.phi s l))
      (iW₀ : bcW₀ D e j₀ φ ⟶ bcW₀ D e j₀ (RSL.phi s l)),
      IsPullback iP (pullback.snd D.f (Spec.map (CommRingCat.ofHom φ)))
        (pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l)))) (Spec.map (RSL.psi s l)) ∧
      IsPullback iW (bcE D e φ) (bcE D e (RSL.phi s l)) iP ∧
      IsPullback iW₀ (bcJ₀ D e j₀ φ) (bcJ₀ D e j₀ (RSL.phi s l)) iW ∧
      iW₀ ≫ pullback.fst j₀ _ = pullback.fst j₀ _ ∧
      iP ≫ pullback.fst D.f _ = pullback.fst D.f _ ∧
      iW ≫ pullback.fst e _ = pullback.fst e _ ∧
      Spec.map (CommRingCat.ofHom φ) = Spec.map (RSL.psi s l) ≫ Spec.map (CommRingCat.ofHom (RSL.phi s l)) ∧
      ∃ (V : Scheme.{0}) (_ : IsAffine V) (g : V ⟶ bcW₀ D e j₀ (RSL.phi s l)) (_ : Etale g)
        (r : pullback g iW₀ ⟶ U), r ≫ j = pullback.snd g iW₀ ∧ u ∈ Set.range r := by sorry
