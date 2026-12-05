-- Prove2me | solution 1 for WeilConjectures.Etale.relativeChartAt_one_isIso_of_chartLineAt
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T00:07:53.640198+00:00
-- url     : https://prove2.me/submissions/9ffdd40d-e9a2-4aa2-a5ff-e23b1cd9c9c6

import Mathlib
import Definitions.hex_3a.hex_20.Def_WeilConjectures_PoincareDuality_FundSuccProjective
import Theorems.hex_46.hex_73.Thm_WeilConjectures_Etale_relativeChartAt_one_conj_chartLineAt

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relativeChartAt_one_isIso_of_chartLineAt`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

private theorem vl6_lpfin {K : Type} [Field K] (B : Type) [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    [IsNoetherianRing B] {Z : Scheme.{0}}
    (p : Z ⟶ Spec (.of (Polynomial B))) [IsFinite p] : LocallyProjective K p := by
  have : IsIso (WeilConjectures.TraceFormula.Additivity.PN.toSpec (Polynomial B) 0) := by
    rw [WeilConjectures.TraceFormula.Additivity.PN.toSpec_eq_π]; infer_instance
  let e := inv (WeilConjectures.TraceFormula.Additivity.PN.toSpec (Polynomial B) 0)
  have : IsProper (p ≫ 𝟙 _) := by rw [Category.comp_id]; infer_instance
  obtain ⟨m, ιZ, hZ, hZπ⟩ := WeilConjectures.PoincareDuality.FundSucc.exists_closedImmersion_PN_of_finite
    (𝟙 (Spec (.of (Polynomial B)))) p 0 e (by simp [e])
  have : IsClosedImmersion ιZ := hZ
  exact WeilConjectures.PoincareDuality.FundSucc.locallyProjective_of_closedImmersion K (Polynomial B)
    p m ιZ (by rw [hZπ, Category.comp_id])

set_option backward.isDefEq.respectTransparency.types false in

/-- From the line chart trace to the relative chart trace in dimension one -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (R : Type) [CommRing R] [Algebra K R] [Algebra.FiniteType K R]
    {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (w : X ⟶ Spec (.of (Polynomial R))) [Flat w] [LocallyOfFinitePresentation w] [LocallyQuasiFinite w]
    {x : X ⟶ Spec (.of R)} (hx : w ≫ (P1.ιU R ≫ P1.π R) = x) (ν : ℕ)
    (hw : ∀ (aw : Model w) [IsFinite aw.p] (haw : LocallyProjective K aw.p) (c : Model x)
      (hc : LocallyProjective K c.p), IsIso ((chartLineAt ℓ hℓ R w aw haw hx c hc).app ν))
    (u : X ⟶ Spec (.of (MvPolynomial (Fin 1) R))) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (hu : u = w ≫ Spec.map (CommRingCat.ofHom
      (Polynomial.mapRingHom (MvPolynomial.isEmptyRingEquiv R (Fin 0)).toRingHom)) ≫
        (relativePolynomialSuccIso R 0).hom)
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p)
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin 1) R)))))
    (hC : LocallyProjective K C.p)
    (hf : u ≫ Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin 1) R))) = x)
    (c : Model x) (hc : LocallyProjective K c.p) :
    IsIso ((relativeChartAt ℓ hℓ R 1 u a ha C hC hf c hc).app ν) := by
  haveI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
  let vY : Spec (.of (Polynomial R)) ⟶ Spec (.of (Polynomial (MvPolynomial (Fin 0) R))) :=
    Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (MvPolynomial.isEmptyRingEquiv R (Fin 0)).toRingHom))
  haveI : IsIso vY := by
    have : IsIso (CommRingCat.ofHom (Polynomial.mapRingHom (MvPolynomial.isEmptyRingEquiv R (Fin 0)).toRingHom)) :=
      (Polynomial.mapEquiv (MvPolynomial.isEmptyRingEquiv R (Fin 0))).toCommRingCatIso.isIso_hom
    infer_instance
  let aw : Model w := ⟨a.P, a.j, a.p ≫ (relativePolynomialSuccIso R 0).inv ≫ inv vY, by
    rw [← Category.assoc, a.fac, hu]; simp [vY]⟩
  haveI : IsFinite aw.p := by
    change IsFinite (a.p ≫ (relativePolynomialSuccIso R 0).inv ≫ inv vY); infer_instance
  have haw : LocallyProjective K aw.p := vl6_lpfin R _
  obtain ⟨γ, δ, hγ, hδ, h⟩ := relativeChartAt_one_conj_chartLineAt ℓ hℓ R w aw haw hx c hc u hu a ha C hC hf ν
  have hL := hw aw haw c hc
  rw [h]
  infer_instance

end WeilConjectures.Etale
end

end
