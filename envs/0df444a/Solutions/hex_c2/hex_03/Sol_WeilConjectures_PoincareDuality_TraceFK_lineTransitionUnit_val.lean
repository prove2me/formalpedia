-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.lineTransitionUnit_val
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T14:50:23.723817+00:00
-- url     : https://prove2.me/submissions/a6b6fa9e-b010-4bf2-b53b-059ecd3f588a

import Mathlib
import Definitions.hex_12.hex_e1.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineClass

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.lineTransitionUnit_val`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.PoincareDuality.TraceFK.lineOverlapIso WeilConjectures.PoincareDuality.TraceFK.lineOverlapIso_snd WeilConjectures.PoincareDuality.TraceFK.topIso_inv_homOfLE from Definitions.hex_12.hex_e1.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineClass

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.P1Coherent
open WeilConjectures.P1Coherent.P1Open
open WeilConjectures.HigherDirectImage.Curve
open WeilConjectures.Etale.GabberAffine

namespace WeilConjectures.PoincareDuality.TraceFK
open private lineOverlapIso lineOverlapIso_snd topIso_inv_homOfLE from Definitions.hex_12.hex_e1.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineClass

variable (A : Type) [CommRing A]

set_option backward.isDefEq.respectTransparency.types false in

/-- The transition unit is the coordinate -/
theorem _root_.solution :
    (lineTransitionUnit A).val =
      (mvInterToV (opU A) (opV A)).appTop ((opV A).topIso.inv (ψV A Polynomial.X)) := by
  have h : (opV A).topIso.inv ≫ (mvInterToV (opU A) (opV A)).appTop =
      ((P1 A).presheaf.map (homOfLE (opW_le_opV A)).op ≫ (opW A).topIso.inv) ≫
        (lineOverlapIso A).hom.appTop := by
    rw [← lineOverlapIso_snd A, Scheme.Hom.comp_appTop, ← Category.assoc, topIso_inv_homOfLE]
  have h' : ψV A ≫ (opV A).topIso.inv ≫ (mvInterToV (opU A) (opV A)).appTop =
      CommRingCat.ofHom (invMap A) ≫ ψW A ≫ (opW A).topIso.inv ≫
        (lineOverlapIso A).hom.appTop := by
    rw [h, Category.assoc, ← Category.assoc (ψV A), ψV_res, Category.assoc]
  let φ := (ψW A ≫ (opW A).topIso.inv ≫ (lineOverlapIso A).hom.appTop).hom
  have hh := congrArg
    (fun m : CommRingCat.of (Polynomial A) ⟶ _ ↦ m.hom (Polynomial.X : Polynomial A)) h'
  change _ = φ (invMap A Polynomial.X) at hh
  change φ (uL A) = _
  rw [← invMap_X A]
  exact hh.symm

end WeilConjectures.PoincareDuality.TraceFK
end

end
