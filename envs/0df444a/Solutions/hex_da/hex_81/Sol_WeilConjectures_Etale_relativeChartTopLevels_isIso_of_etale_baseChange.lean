-- Prove2me | solution 1 for WeilConjectures.Etale.relativeChartTopLevels_isIso_of_etale_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T04:27:44.849776+00:00
-- url     : https://prove2.me/submissions/cf720bbe-50a7-4f98-a70f-0331441e1f89

import Mathlib
import Theorems.hex_63.hex_d5.Thm_WeilConjectures_Etale_isIso_higherShriekBaseChange_of_etale
import Theorems.hex_a1.hex_41.Thm_WeilConjectures_Etale_relativeChartTopLevels_baseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relativeChartTopLevels_isIso_of_etale_baseChange`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

/-- Being an isomorphism for the chart trace is preserved by étale base change -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {A A' : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing A'] [Algebra K A'] [Algebra.FiniteType K A'] (φ : A →ₐ[K] A')
    [Etale (Spec.map (CommRingCat.ofHom φ.toRingHom))] (d : ℕ)
    {X X' : Scheme.{0}}
    (u : X ⟶ Spec (.of (MvPolynomial (Fin d) A)))
    [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    [TopologicalSpace.NoetherianSpace X]
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p)
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A)))))
    (hC : LocallyProjective K C.p)
    (c : Model (u ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A)))))
    (hc : LocallyProjective K c.p)
    (u' : X' ⟶ Spec (.of (MvPolynomial (Fin d) A')))
    [Flat u'] [LocallyOfFinitePresentation u'] [LocallyQuasiFinite u']
    [TopologicalSpace.NoetherianSpace X']
    (a' : Model u') [IsFinite a'.p] (ha' : LocallyProjective K a'.p)
    (C' : Model (Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin d) A')))))
    (hC' : LocallyProjective K C'.p)
    (c' : Model (u' ≫ Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin d) A')))))
    (hc' : LocallyProjective K c'.p)
    {vX : X' ⟶ X} {vPa : a'.P ⟶ a.P} {vPC : C'.P ⟶ C.P} {vPc : c'.P ⟶ c.P}
    (hJa : IsPullback vX a'.j a.j vPa)
    (hPa : IsPullback vPa a'.p a.p
      (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin d) φ.toRingHom))))
    (hJC : IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin d) φ.toRingHom)))
      C'.j C.j vPC)
    (hPC : IsPullback vPC C'.p C.p (Spec.map (CommRingCat.ofHom φ.toRingHom)))
    (hJc : IsPullback vX c'.j c.j vPc)
    (hPc : IsPullback vPc c'.p c.p (Spec.map (CommRingCat.ofHom φ.toRingHom))) (ν : ℕ)
    (h : IsIso ((relativeChartTopLevels ℓ hℓ A d u a ha C hC c hc).app ν)) :
    IsIso ((relativeChartTopLevels ℓ hℓ A' d u' a' ha' C' hC' c' hc').app ν) := by
  have e := relativeChartTopLevels_baseChange ℓ hℓ φ d u a ha C hC c hc u' a' ha' C' hC' c' hc'
    hJa hPa hJC hPC hJc hPc ν
  have hβ : IsIso ((higherShriekBaseChangeLevels ℓ c.j c.p c'.j c'.p hJc hPc (2 * d)).app ν) := by
    haveI := isIso_higherShriekBaseChange_of_etale c.j c.p c'.j c'.p hJc hPc (2 * d)
    simp only [higherShriekBaseChangeLevels, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.associator_inv_app, Functor.associator_hom_app, Category.id_comp]
    infer_instance
  have hcomp : IsIso ((higherShriekBaseChangeLevels ℓ c.j c.p c'.j c'.p hJc hPc (2 * d)).app ν ≫
      (relativeChartTopLevels ℓ hℓ A' d u' a' ha' C' hC' c' hc').app ν) := by
    rw [← e]; infer_instance
  exact IsIso.of_isIso_comp_left ((higherShriekBaseChangeLevels ℓ c.j c.p c'.j c'.p hJc hPc (2 * d)).app ν) _

end WeilConjectures.Etale
end

end
