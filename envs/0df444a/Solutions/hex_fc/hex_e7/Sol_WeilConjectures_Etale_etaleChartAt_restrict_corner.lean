-- Prove2me | solution 1 for WeilConjectures.Etale.etaleChartAt_restrict_corner
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T07:25:58.74405+00:00
-- url     : https://prove2.me/submissions/bfc3fbe1-b74f-435e-8cda-e3aa5dad5e43

import Mathlib
import Theorems.hex_44.hex_ce.Thm_WeilConjectures_Etale_etaleChartAt_restrict_corner_of_finiteType

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.etaleChartAt_restrict_corner`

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

local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

/-- Restriction of the étale side of (2.9.3) to one copy -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {A' : Type} [CommRing A'] [Algebra K A'] [Algebra.FiniteType K A'] (e : ℕ) (χ : A' →ₐ[K] K)
    (σ : Spec (.of K) ⟶ Spec (.of A')) [IsOpenImmersion σ]
    (hσ : Spec.map (CommRingCat.ofHom χ.toRingHom) = σ)
    (σ' : Spec (.of (MvPolynomial (Fin e) K)) ⟶ Spec (.of (MvPolynomial (Fin e) A'))) [IsOpenImmersion σ']
    (hσ' : Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) χ.toRingHom)) = σ')
    [TopologicalSpace.NoetherianSpace (Spec (.of (MvPolynomial (Fin e) A')))]
    [TopologicalSpace.NoetherianSpace (Spec (.of (MvPolynomial (Fin e) K)))]
    (u : Spec (.of A') ⟶ Spec (.of A)) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (m : Model u) [IsFinite m.p] (hm : LocallyProjective K m.p)
    (C' : Model (Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin e) A')))))
    (hC' : LocallyProjective K C'.p)
    {f : Spec (.of (MvPolynomial (Fin e) A')) ⟶ Spec (.of A)}
    (hf' : Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin e) A'))) ≫ u = f)
    (c : Model f) (hc : LocallyProjective K c.p)
    (uσ : Spec (.of K) ⟶ Spec (.of A)) [Flat uσ] [LocallyOfFinitePresentation uσ] [LocallyQuasiFinite uσ]
    (huσ : σ ≫ u = uσ)
    (mσ : Model uσ)
    (hmσ : mσ = ({ P := m.P, j := σ ≫ m.j, p := m.p, fac := by rw [Category.assoc, m.fac, huσ] } : Model uσ))
    [IsFinite mσ.p] (hmσ' : LocallyProjective K mσ.p)
    (C'σ : Model (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin e) K)))))
    (hC'σ : LocallyProjective K C'σ.p) {vσ : C'σ.P ⟶ C'.P}
    (hJσ : IsPullback σ' C'σ.j C'.j vσ) (hPσ : IsPullback vσ C'σ.p C'.p σ)
    {fσ : Spec (.of (MvPolynomial (Fin e) K)) ⟶ Spec (.of A)} (hfσ : σ' ≫ f = fσ)
    (hfσ' : Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin e) K))) ≫ uσ = fσ)
    (cσ : Model fσ)
    (hcσ : cσ = ({ P := c.P, j := σ' ≫ c.j, p := c.p, fac := by rw [Category.assoc, c.fac, hfσ] } : Model fσ))
    (hcσ' : LocallyProjective K cσ.p)
    [IsLocallyNoetherian (Spec (.of A))]
    [LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    (hS : IsUnit (ℓ : Γ(Spec (.of A), ⊤)))
    (hι : LocallyProjective K (𝟙 (Spec (.of (MvPolynomial (Fin e) A')))))
    (hdc : ∀ s : Spec (.of A), topologicalKrullDim ↥((c.j ≫ c.p).base ⁻¹' {s}) ≤ (e + 0 : ℕ))
    (h₁ : cσ.j ≫ cσ.p = ((σ' ≫ 𝟙 (Spec (.of (MvPolynomial (Fin e) A')))) ≫ c.j) ≫ c.p)
    [∀ x, ((lerayShriekAb σ' (𝟙 (Spec (.of (MvPolynomial (Fin e) A'))))).obj
      ((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) K))) ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ)]
    (ν : ℕ)
    (E : CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) K))) ⋙ higher cσ (2 * e) ≅
      CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) K))) ⋙
        RfShriek.higher σ' (𝟙 (Spec (.of (MvPolynomial (Fin e) A')))) 0 ⋙ RfShriek.higher c.j c.p (2 * e))
    (hE : E = (lerayShriekCorner (Spec.map (CommRingCat.ofHom (algebraMap K A)))
      cσ.j cσ.p c.j c.p σ' (𝟙 (Spec (.of (MvPolynomial (Fin e) A')))) hcσ' hc hι h₁ (e + 0) 0 ℓ hdc hS
      (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) K))))
      (constantLevelComplex_isLevel ℓ (Spec (.of (MvPolynomial (Fin e) K))))
      (fun x b => constantLevelShriek_isPrimary ℓ σ' (𝟙 (Spec (.of (MvPolynomial (Fin e) A')))) x b))) :
    E.hom.app ν ≫ (RfShriek.higher c.j c.p (2 * e)).map ((openCounitLevels ℓ σ').app ν) ≫
        (etaleChartAt ℓ hℓ A A' e u m hm C' hC' hf' c hc).app ν =
      (etaleChartAt ℓ hℓ A K e uσ mσ hmσ' C'σ hC'σ hfσ' cσ hcσ').app ν := by
  exact WeilConjectures.Etale.etaleChartAt_restrict_corner_of_finiteType ℓ hℓ A e χ σ hσ σ' hσ' u m hm C' hC' hf' c hc uσ huσ mσ hmσ hmσ' C'σ hC'σ hJσ hPσ hfσ hfσ' cσ hcσ hcσ' hS hι hdc h₁ ν E hE

end WeilConjectures.Etale
end

end
