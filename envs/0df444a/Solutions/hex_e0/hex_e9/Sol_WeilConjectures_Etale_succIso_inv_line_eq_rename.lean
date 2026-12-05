-- Prove2me | solution 1 for WeilConjectures.Etale.succIso_inv_line_eq_rename
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:09:14.029516+00:00
-- url     : https://prove2.me/submissions/8727fb3d-13c4-49be-aa82-c818cab4119e

import Mathlib
import Definitions.hex_c4.hex_dc.Def_WeilConjectures_PoincareDuality_TraceFKRelativePolynomialGeometry

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.succIso_inv_line_eq_rename`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry
open WeilConjectures.ProjLine
open WeilConjectures.PoincareDuality.TraceFK (relativePolynomialSuccIso)

namespace WeilConjectures.Etale

/-- The projection of $\mathbb A^{n+1}_A$ forgetting the first coordinate -/
theorem _root_.solution (A : Type) [CommRing A] (n : ℕ) :
    (relativePolynomialSuccIso A n).inv ≫ (P1.ιU (MvPolynomial (Fin n) A) ≫ P1.π (MvPolynomial (Fin n) A)) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := A) (Fin.succ : Fin n → Fin (n + 1))).toRingHom) := by
  rw [P1.ιU_π]
  change Spec.map (CommRingCat.ofHom (MvPolynomial.finSuccEquiv A n).symm.toRingEquiv.toRingHom) ≫ _ = _
  rw [← Spec.map_comp]
  congr 1
  ext1
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply]
    apply (MvPolynomial.finSuccEquiv A n).injective
    simp [MvPolynomial.finSuccEquiv_apply]
  · intro j
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply]
    apply (MvPolynomial.finSuccEquiv A n).injective
    simp [MvPolynomial.finSuccEquiv_apply]

end WeilConjectures.Etale
end

end
