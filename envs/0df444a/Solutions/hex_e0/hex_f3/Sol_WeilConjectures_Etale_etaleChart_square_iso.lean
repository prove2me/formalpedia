-- Prove2me | solution 1 for WeilConjectures.Etale.etaleChart_square_iso
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T07:30:47.762598+00:00
-- url     : https://prove2.me/submissions/d538088c-eaaa-40ad-b1f6-1d37e932c2da

import Mathlib
import Theorems.hex_32.hex_8a.Thm_WeilConjectures_Etale_etaleChart_square_iso_same
import Theorems.hex_ba.hex_7a.Thm_WeilConjectures_Etale_relativeChartAt_indep

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.etaleChart_square_iso`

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

/-- The square (2.9.3) for an automorphism of the base field -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (ψ : K →ₐ[K] K) (e : ℕ)
    (u : Spec (.of K) ⟶ Spec (.of K)) (hψ : Spec.map (CommRingCat.ofHom ψ.toRingHom) = u)
    (hue : Etale u) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (u' : Spec (.of (MvPolynomial (Fin e) K)) ⟶ Spec (.of (MvPolynomial (Fin e) K)))
    (hψ' : Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) ψ.toRingHom)) = u')
    [Flat u'] [LocallyOfFinitePresentation u'] [LocallyQuasiFinite u']
    [TopologicalSpace.NoetherianSpace (Spec (.of (MvPolynomial (Fin e) K)))]
    (m' : Model u') [IsFinite m'.p] (hm' : LocallyProjective K m'.p)
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin e) K)))))
    (hC : LocallyProjective K C.p)
    (m : Model u) [IsFinite m.p] (hm : LocallyProjective K m.p)
    (C' : Model (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin e) K)))))
    (hC' : LocallyProjective K C'.p)
    {vPC : C'.P ⟶ C.P} (hJC : IsPullback u' C'.j C.j vPC) (hPC : IsPullback vPC C'.p C.p u)
    {f : Spec (.of (MvPolynomial (Fin e) K)) ⟶ Spec (.of K)}
    (hf : u' ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin e) K))) = f)
    (hf' : Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin e) K))) ≫ u = f)
    (c : Model f) (hc : LocallyProjective K c.p) :
    relativeChartAt ℓ hℓ K e u' m' hm' C hC hf c hc = etaleChartAt ℓ hℓ K K e u m hm C' hC' hf' c hc := by
  have : IsNoetherianRing (MvPolynomial (Fin e) K) := inferInstance
  have : SmoothOfRelativeDimension e f := by
    rw [← hf']
    have hu : u = 𝟙 _ := by
      rw [← hψ, show ψ = AlgHom.id K K from Subsingleton.elim _ _]
      exact Spec.map_id _
    subst hu
    rw [Category.comp_id]
    exact relativePolynomial_smooth K e
  rw [relativeChartAt_indep ℓ hℓ K e u' u' hf hf m' hm' m' hm' C C' hC hC' c hc]
  exact etaleChart_square_iso_same ℓ hℓ ψ e u hψ hue u' hψ' m' hm' m hm C' hC' hf hf' c hc

end WeilConjectures.Etale
end

end
