-- Prove2me | solution 1 for WeilConjectures.Etale.exists_eq_zero_of_filtered_constructible_images
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T23:08:56.194316+00:00
-- url     : https://prove2.me/submissions/b7664c4b-dd08-423a-8b09-d9c4b3c281bc

import Mathlib
import Theorems.hex_0e.hex_f2.Thm_WeilConjectures_PoincareDuality_FundSuccOneNbhd_exists_eq_zero_of_stalks
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_eq_zero_of_filtered_constructible_images`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale TopologicalSpace
open WeilConjectures.Etale

open WeilConjectures WeilConjectures.Etale in

/-- A filtered family of maps of constructible sheaves, zero at every point, has a zero member -/
theorem _root_.solution
    {S : Scheme.{0}} [NoetherianSpace S] {ι : Type} [Nonempty ι]
    {M : SmallEtaleAbelianSheaf S} (hM : IsConstructibleTorsion M)
    (N : ι → SmallEtaleAbelianSheaf S) (hN : ∀ i, IsConstructibleTorsion (N i))
    (u : ∀ i, N i ⟶ M)
    (hdir : ∀ i j, ∃ k, (∃ v : N k ⟶ N i, v ≫ u i = u k) ∧ ∃ w : N k ⟶ N j, w ≫ u j = u k)
    (hpt : ∀ t : S, ∃ i, (sf (Scheme.pointSmallEtale (geomPt S t))).map (u i) = 0) :
    ∃ i, u i = 0 := by
  refine WeilConjectures.PoincareDuality.FundSuccOneNbhd.exists_eq_zero_of_stalks hM N hN u hdir ?_
  intro t x hx
  obtain ⟨i, hi⟩ := hpt t
  obtain ⟨y, rfl⟩ := hx i
  rw [hi]
  rfl
end

end
