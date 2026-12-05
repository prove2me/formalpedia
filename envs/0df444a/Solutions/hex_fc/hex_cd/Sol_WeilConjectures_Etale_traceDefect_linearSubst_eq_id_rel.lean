-- Prove2me | solution 1 for WeilConjectures.Etale.traceDefect_linearSubst_eq_id_rel
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T04:44:35.447493+00:00
-- url     : https://prove2.me/submissions/abd3f628-013e-4b81-9cc2-e039b2ab44fb

import Mathlib
import Theorems.hex_33.hex_31.Thm_WeilConjectures_Etale_eq_of_pullback_rationalPoints
import Theorems.hex_1e.hex_2e.Thm_WeilConjectures_Etale_exists_algHom_of_section
import Theorems.hex_38.hex_b2.Thm_WeilConjectures_Etale_linearSubstIso_isPullback
import Theorems.hex_d0.hex_11.Thm_WeilConjectures_Etale_traceDefect_baseChange
import Theorems.hex_7b.hex_f8.Thm_WeilConjectures_Etale_traceDefect_linearSubst_eq_id
import Theorems.hex_f1.hex_69.Thm_WeilConjectures_Etale_RelativeModel_relativePolynomialModel_baseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.traceDefect_linearSubst_eq_id_rel`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.TraceFK (relativePolynomialModel relativePolynomialModel_locallyProjective)


namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

/-- A linear change of coordinates does not change the trace of affine space -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (d : ℕ)
    (g : Matrix.GeneralLinearGroup (Fin d) K) :
    traceDefect ℓ hℓ A d (relativePolynomialModel K A d) (relativePolynomialModel_locallyProjective K A d)
      (linearSubstIso A d (Matrix.GeneralLinearGroup.map (algebraMap K A) g))
      (linearSubstIso_hom_comp_structure A d (Matrix.GeneralLinearGroup.map (algebraMap K A) g)) = 𝟙 _ := by
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  refine NatTrans.ext (funext fun ν ↦ ?_)
  apply eq_of_pullback_rationalPoints (Spec.map (CommRingCat.ofHom (algebraMap K A)))
  intro x hx
  obtain ⟨φ, rfl⟩ := exists_algHom_of_section x hx
  obtain ⟨i, hJ, hP⟩ := WeilConjectures.Etale.RelativeModel.relativePolynomialModel_baseChange K φ d
  have hE := linearSubstIso_isPullback φ.toRingHom d (Matrix.GeneralLinearGroup.map (algebraMap K A) g)
  have hg : Matrix.GeneralLinearGroup.map φ.toRingHom (Matrix.GeneralLinearGroup.map (algebraMap K A) g) = g := by
    ext i j
    simp [Matrix.GeneralLinearGroup.map]
  rw [hg] at hE
  have h2 := traceDefect_baseChange ℓ hℓ φ d (relativePolynomialModel K A d)
    (relativePolynomialModel_locallyProjective K A d) (relativePolynomialModel K K d)
    (relativePolynomialModel_locallyProjective K K d) hJ hP
    (linearSubstIso A d (Matrix.GeneralLinearGroup.map (algebraMap K A) g))
    (linearSubstIso_hom_comp_structure A d (Matrix.GeneralLinearGroup.map (algebraMap K A) g))
    (linearSubstIso K d g) (linearSubstIso_hom_comp_structure K d g) hE ν
  rw [traceDefect_linearSubst_eq_id ℓ hℓ d g] at h2
  simp only [NatTrans.id_app] at h2
  simp only [NatTrans.id_app, CategoryTheory.Functor.map_id]
  exact (cancel_mono _).mp (h2.trans (Category.id_comp _).symm)

end WeilConjectures.Etale
end

end
