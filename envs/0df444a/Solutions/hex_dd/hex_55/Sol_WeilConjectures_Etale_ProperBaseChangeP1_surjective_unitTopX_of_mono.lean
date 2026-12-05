-- Prove2me | solution 1 for WeilConjectures.Etale.ProperBaseChangeP1.surjective_unitTopX_of_mono
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:54:54.391038+00:00
-- url     : https://prove2.me/submissions/fb7ec590-230d-429e-90d8-50dc8cbc7510

import Mathlib
import Definitions.hex_f6.hex_f4.Def_WeilConjectures_Etale_ProperBaseChangeP1GenericHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.ProperBaseChangeP1.surjective_unitTopX_of_mono`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.ProperBaseChangeP1

open WeilConjectures.Etale.HenselPair WeilConjectures.Etale.TorsionColim

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {X Z : Scheme.{u}} (i : Z ⟶ X)

/-- Surjectivity on global sections along a subscheme passes to subsheaves -/
theorem _root_.solution (hZ : OpenNbhdTotal i) {F G : SmallEtaleAbelianSheaf X}
    (φ : F ⟶ G) [Mono φ] (hG : Function.Surjective (unitTopX i G)) :
    Function.Surjective (unitTopX i F) := by
  intro t
  let iφ := (smallEtalePullback i).map φ
  obtain ⟨s, hs⟩ := hG (iφ.hom.app (op (topZX i)) t)
  have hz : (smallEtalePullback i).map φ ≫ (smallEtalePullback i).map (cokernel.π φ) = 0 := by
    rw [← Functor.map_comp, cokernel.condition, Functor.map_zero]
  have h0 : unitTopX i (cokernel φ) ((cokernel.π φ).hom.app (op (topEtale X)) s) = 0 := by
    rw [unitTopX_naturality, hs]
    have := ConcreteCategory.congr_hom (congrArg (fun ψ ↦ ψ.hom.app (op (topZX i))) hz) t
    exact this
  have hp : (cokernel.π φ).hom.app (op (topEtale X)) s = 0 :=
    injective_unitTopX i hZ (cokernel φ) (h0.trans (map_zero _).symm)
  obtain ⟨r, hr⟩ := exists_preimage_of_cokernel φ (topEtale X) s hp
  refine ⟨r, ?_⟩
  apply injective_app_of_mono iφ (topZX i)
  rw [← unitTopX_naturality, hr, hs]

attribute [instance] FinDatum.isFinite

end WeilConjectures.Etale.ProperBaseChangeP1
end

end
