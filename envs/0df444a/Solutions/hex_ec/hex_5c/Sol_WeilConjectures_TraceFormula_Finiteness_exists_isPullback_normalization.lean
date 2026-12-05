-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_isPullback_normalization
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T18:23:31.156662+00:00
-- url     : https://prove2.me/submissions/b66b2cd5-a6a5-46cf-865a-687d838535b3

import Mathlib
import Definitions.hex_20.hex_6a.Def_WeilConjectures_TraceFormula_FinitenessNormalRadBC

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_isPullback_normalization`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false

universe u

section NormalizationIso

variable {X X' Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
  (f' : X' ⟶ Y) [QuasiCompact f'] [QuasiSeparated f'] (e : X' ≅ X) (H : f' = e.hom ≫ f)

end NormalizationIso

/-- Normalization commutes with smooth base change -/
theorem _root_.solution {X X' Y Y' : Scheme.{u}} {w : X' ⟶ X} {f' : X' ⟶ Y'}
    {f : X ⟶ Y} {g : Y' ⟶ Y} (sq : IsPullback w f' f g) [Smooth g] [QuasiCompact f]
    [QuasiSeparated f] [QuasiCompact f'] [QuasiSeparated f'] :
    ∃ Ψ : f'.normalization ⟶ f.normalization,
      IsPullback Ψ f'.fromNormalization f.fromNormalization g ∧
        f'.toNormalization ≫ Ψ = w ≫ f.toNormalization := by
  have H : f' = sq.isoPullback.hom ≫ pullback.snd f g := (IsPullback.isoPullback_hom_snd _).symm
  let N1 := normalizationIsoOfEq (pullback.snd f g) f' sq.isoPullback H
  let N2 := asIso (f.normalizationPullback g)
  refine ⟨N1.hom ≫ N2.hom ≫ pullback.fst _ _, ?_, ?_⟩
  · have c : CommSq (N1.hom ≫ N2.hom) f'.fromNormalization (pullback.snd _ _) (𝟙 _) :=
      ⟨by simp [N1, N2]⟩
    have := (IsPullback.of_horiz_isIso c).paste_horiz (IsPullback.of_hasPullback
      f.fromNormalization g)
    rw [Category.id_comp, Category.assoc] at this
    exact this
  · simp only [N1, N2, asIso_hom, toNormalization_normalizationIsoOfEq_hom_assoc,
      Scheme.Hom.toNormalization_normalizationPullback_fst, IsPullback.isoPullback_hom_fst_assoc]

section BaseChange

variable {A : Type} [CommRing A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme)
  (B : Type) [CommRing B] [Algebra A B] (B' : Type) [CommRing B'] [Algebra A B'] [Algebra B B']
  [IsScalarTower A B B']

variable [IsFinite p] [IsNoetherianRing B] [IsNoetherianRing B']
  [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B B')))]

end BaseChange

end WeilConjectures.TraceFormula.Finiteness
end

end
