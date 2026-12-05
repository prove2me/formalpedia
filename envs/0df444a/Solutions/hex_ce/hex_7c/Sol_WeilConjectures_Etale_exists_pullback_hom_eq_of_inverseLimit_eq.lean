-- Prove2me | solution 1 for WeilConjectures.Etale.exists_pullback_hom_eq_of_inverseLimit_eq
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T23:13:24.207354+00:00
-- url     : https://prove2.me/submissions/01cb647c-63c6-498a-aac4-729076f498d3

import Mathlib
import Theorems.hex_2c.hex_fc.Thm_WeilConjectures_Etale_constructible_equality_locus_and_eventual_equality

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_pullback_hom_eq_of_inverseLimit_eq`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open WeilConjectures WeilConjectures.Etale in

/-- Two maps of constructible sheaves equal on the limit are equal at a stage -/
theorem _root_.solution
    {I : Type} [Category.{0} I] [IsCofilteredOrEmpty I]
    (D : I ⥤ Scheme.{0}) (c : Cone D) (hc : IsLimit c)
    [∀ {i j} (h : i ⟶ j), IsAffineHom (D.map h)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (i : I) [TopologicalSpace.NoetherianSpace (D.obj i)]
    {F G : SmallEtaleAbelianSheaf (D.obj i)} (a b : F ⟶ G)
    (hF : IsConstructibleTorsion F) (hG : IsConstructibleTorsion G)
    (heq : (smallEtalePullback (c.π.app i)).map a =
      (smallEtalePullback (c.π.app i)).map b) :
    ∃ (j : I) (g : j ⟶ i), (smallEtalePullback (D.map g)).map a =
      (smallEtalePullback (D.map g)).map b := by
  exact (WeilConjectures.Etale.constructible_equality_locus_and_eventual_equality
    D c hc i a b hF hG heq).2
end

end
