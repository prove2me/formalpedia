-- Prove2me | Theorems.hex_39.hex_61.Thm_WeilConjectures_Etale_chartFibre_baseChange
-- name    : WeilConjectures.Etale.chartFibre_baseChange
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:37.069447+00:00
-- url     : https://prove2.me/theorems/39618895-b41c-581a-b538-a8407d5c118b
-- title:
--   The geometric fibre of a chart through an intermediate base change
-- statement:
--   Let $\varphi:A\to C$, $\rho':C\to\Omega$, $\rho=\rho'\varphi$, open immersions $a:X\to P$, $a':X'\to P'$ and $p_\Gamma:P\to\mathbb P^1_A$, $p_\Gamma':P'\to\mathbb P^1_C$ related by cartesian squares along $\mathbb P^1_C\to\mathbb P^1_A$ and $\operatorname{Spec}C\to\operatorname{Spec}A$, and let $p':P_\Omega\to\mathbb P^1_\Omega$ be the fibre of $P$ at $\operatorname{Spec}\Omega\to\operatorname{Spec}A$ over $\mathbb P^1_\Omega$ (cartesian over $p_\Gamma$). Then there are $\mathbb P^1_\Omega\to\mathbb P^1_C$ (cartesian over $\rho'$), $i_F:P_\Omega\to P'$ and $u_F:X\times_PP_\Omega\to X'$ such that the squares of $(a',i_F,u_F)$ and of $(p',p_\Gamma')$ are cartesian and $i_F$ is compatible with the projections to $P$ and $\operatorname{Spec}\Omega$.
-- source:
--   Stacks Project, chapter Categories (chapter PDF compiled 2026-07-14), Section 6 (Fibre products), pasting of cartesian squares, p. 9–10. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7f.hex_82.Def_WeilConjectures_ProjectiveLine

set_option autoImplicit false
open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.ProjLine

theorem WeilConjectures.Etale.chartFibre_baseChange {A C Ω : Type} [CommRing A] [CommRing C] [Field Ω]
    (φ : A →+* C) (ρ' : C →+* Ω) (ρ : A →+* Ω) (hρ : ρ'.comp φ = ρ)
    {X P X' P' : Scheme.{0}} (a : X ⟶ P) [IsOpenImmersion a] (a' : X' ⟶ P') [IsOpenImmersion a']
    {vX : X' ⟶ X} {vP : P' ⟶ P} (hJf : IsPullback vX a' a vP) (pΓ : P ⟶ P1 A) (pΓ' : P' ⟶ P1 C)
    {g' : P1 C ⟶ P1 A} (hvP : IsPullback vP pΓ' pΓ g')
    (hgP : IsPullback g' (P1.π C) (P1.π A) (Spec.map (CommRingCat.ofHom φ)))
    (hPf : IsPullback vP (pΓ' ≫ P1.π C) (pΓ ≫ P1.π A) (Spec.map (CommRingCat.ofHom φ)))
    {v : P1 Ω ⟶ P1 A} (hv : IsPullback v (P1.π Ω) (P1.π A) (Spec.map (CommRingCat.ofHom ρ)))
    (p' : pullback (pΓ ≫ P1.π A) ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫
      Spec.map (CommRingCat.ofHom φ)) ⟶ P1 Ω)
    (hP : IsPullback (pullback.fst (pΓ ≫ P1.π A) ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫
      Spec.map (CommRingCat.ofHom φ))) p' pΓ v)
    (hp' : p' ≫ P1.π Ω = pullback.snd (pΓ ≫ P1.π A) ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫
      Spec.map (CommRingCat.ofHom φ))) :
    ∃ (v' : P1 Ω ⟶ P1 C)
      (iF : pullback (pΓ ≫ P1.π A) ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫
        Spec.map (CommRingCat.ofHom φ)) ⟶ P')
      (uF : pullback a (pullback.fst (pΓ ≫ P1.π A) ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫
        Spec.map (CommRingCat.ofHom φ))) ⟶ X'),
      IsPullback v' (P1.π Ω) (P1.π C) (Spec.map (CommRingCat.ofHom ρ')) ∧
      IsPullback uF (pullback.snd a (pullback.fst (pΓ ≫ P1.π A) ((𝟙 (Spec (.of Ω)) ≫
        Spec.map (CommRingCat.ofHom ρ')) ≫ Spec.map (CommRingCat.ofHom φ)))) a' iF ∧
      IsPullback iF p' pΓ' v' ∧
      iF ≫ vP = pullback.fst (pΓ ≫ P1.π A) ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫
        Spec.map (CommRingCat.ofHom φ)) ∧
      iF ≫ pΓ' ≫ P1.π C = pullback.snd (pΓ ≫ P1.π A) ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫
        Spec.map (CommRingCat.ofHom φ)) ≫ (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) := by sorry
