-- Prove2me | solution 1 for WeilConjectures.Etale.relativeChartAt_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T04:27:42.382759+00:00
-- url     : https://prove2.me/submissions/4f080d3d-30f1-4a19-a8a9-cdad5bd4de6f

import Mathlib
import Definitions.hex_56.hex_f5.Def_WeilConjectures_Etale_RelativeChartAtHeavy
import Theorems.hex_a1.hex_41.Thm_WeilConjectures_Etale_relativeChartTopLevels_baseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relativeChartAt_baseChange`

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

/-- (Var 2) for the chart trace with separately given models of the structure maps -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {A A' : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing A'] [Algebra K A'] [Algebra.FiniteType K A'] (φ : A →ₐ[K] A') (d : ℕ)
    {X X' : Scheme.{0}}
    (u : X ⟶ Spec (.of (MvPolynomial (Fin d) A)))
    [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    [TopologicalSpace.NoetherianSpace X]
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p)
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A)))))
    (hC : LocallyProjective K C.p)
    {f : X ⟶ Spec (.of A)} (hf : u ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))) = f)
    (c : Model f) (hc : LocallyProjective K c.p)
    (u' : X' ⟶ Spec (.of (MvPolynomial (Fin d) A')))
    [Flat u'] [LocallyOfFinitePresentation u'] [LocallyQuasiFinite u']
    [TopologicalSpace.NoetherianSpace X']
    (a' : Model u') [IsFinite a'.p] (ha' : LocallyProjective K a'.p)
    (C' : Model (Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin d) A')))))
    (hC' : LocallyProjective K C'.p)
    {f' : X' ⟶ Spec (.of A')}
    (hf' : u' ≫ Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin d) A'))) = f')
    (c' : Model f') (hc' : LocallyProjective K c'.p)
    {vX : X' ⟶ X} {vPa : a'.P ⟶ a.P} {vPC : C'.P ⟶ C.P} {vPc : c'.P ⟶ c.P}
    (hJa : IsPullback vX a'.j a.j vPa)
    (hPa : IsPullback vPa a'.p a.p
      (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin d) φ.toRingHom))))
    (hJC : IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin d) φ.toRingHom)))
      C'.j C.j vPC)
    (hPC : IsPullback vPC C'.p C.p (Spec.map (CommRingCat.ofHom φ.toRingHom)))
    (hJc : IsPullback vX c'.j c.j vPc)
    (hPc : IsPullback vPc c'.p c.p (Spec.map (CommRingCat.ofHom φ.toRingHom))) (ν : ℕ) :
    (smallEtalePullback (Spec.map (CommRingCat.ofHom φ.toRingHom))).map
        ((relativeChartAt ℓ hℓ A d u a ha C hC hf c hc).app ν) ≫
        (constIso (Spec.map (CommRingCat.ofHom φ.toRingHom)) ((CurveTr.Lseq ℓ).obj ν)).hom =
      (higherShriekBaseChangeLevels ℓ c.j c.p c'.j c'.p hJc hPc (2 * d)).app ν ≫
        (relativeChartAt ℓ hℓ A' d u' a' ha' C' hC' hf' c' hc').app ν := by
  subst hf hf'
  exact relativeChartTopLevels_baseChange ℓ hℓ φ d u a ha C hC c hc u' a' ha' C' hC' c' hc' hJa hPa hJC hPC hJc hPc ν

end WeilConjectures.Etale
end

end
