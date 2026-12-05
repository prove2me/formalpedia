-- Prove2me | solution 1 for WeilConjectures.Etale.RSStrict.higherFibreClass_transport
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:43:58.579833+00:00
-- url     : https://prove2.me/submissions/5b5a3388-ab3b-4fff-87b2-132479e8a564

import Mathlib
import Theorems.hex_b5.hex_77.Thm_WeilConjectures_CurveTrace_Nonreduced_higherFibreClass_naturality

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.RSStrict.higherFibreClass_transport`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.CurveTrace.Nonreduced

namespace WeilConjectures.Etale.RSStrict

set_option backward.isDefEq.respectTransparency.types false in

/-- Fibre classes are transported by isomorphisms of direct images -/
theorem _root_.solution {P S : Scheme.{0}} {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (π : P ⟶ S) (s : Spec (.of Ω) ⟶ S) {F G : SmallEtaleAbelianSheaf P}
    (a : F ⟶ G) (E : (higherDirectImage π 2).obj F ≅ (higherDirectImage π 2).obj G)
    (hE : E.hom = (higherDirectImage π 2).map a) (z : F.H 2) (w : G.H 2)
    (hw : Sheaf.H.map a 2 z = w) :
    higherFibreClass π s 2 F z =
      (Scheme.pointSmallEtale s).sheafFiber.map E.inv (higherFibreClass π s 2 G w) := by
  let Φ := (Scheme.pointSmallEtale s).sheafFiber (A := Ab.{1})
  let I := Φ.mapIso E
  let x := higherFibreClass π s 2 F z
  let y := higherFibreClass π s 2 G w
  have hxy : I.hom x = y := by
    change Φ.map E.hom x = y
    rw [hE]
    exact (higherFibreClass_naturality π s 2 a z).trans
      (congrArg (higherFibreClass π s 2 G) hw)
  have hx : x = I.inv (I.hom x) := by
    have h := ConcreteCategory.congr_hom I.hom_inv_id x
    simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using h.symm
  exact hx.trans (congrArg I.inv hxy)

end WeilConjectures.Etale.RSStrict
end

end
