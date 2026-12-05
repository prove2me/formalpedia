-- Prove2me | solution 1 for Polynomial.henselianOrigin_residue_isSepClosed
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:26:35.30415+00:00
-- url     : https://prove2.me/submissions/02f2cc1c-64ac-4a04-abfd-add0b90d8d7f

import Mathlib
import Definitions.hex_44.hex_bf.Def_Polynomial_HenselianOriginResidueEquivHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `Polynomial.henselianOrigin_residue_isSepClosed`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section
universe u
open IsLocalRing
open WeilConjectures.Etale.Henselization
namespace Polynomial

/-- The residue field of $R\langle t\rangle$ is separably closed -/
theorem _root_.solution
    (R : Type u) [CommRing R] [IsLocalRing R] [IsSepClosed (ResidueField R)] :
    IsSepClosed (ResidueField (henselianOrigin R)) := by
  let e := henselianOriginResidueEquiv R
  refine ⟨fun p hp ↦ ?_⟩
  have hs := (IsSepClosed.splits_codomain (f := e.toRingHom) p hp).map e.symm.toRingHom
  have hid : e.symm.toRingHom.comp e.toRingHom = RingHom.id _ := by
    ext x
    simp
  rw [Polynomial.map_map, hid, Polynomial.map_id] at hs
  exact hs

end Polynomial
end

end
