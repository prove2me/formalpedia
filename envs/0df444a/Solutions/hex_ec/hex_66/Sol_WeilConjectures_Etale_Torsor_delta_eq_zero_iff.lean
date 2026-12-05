-- Prove2me | solution 1 for WeilConjectures.Etale.Torsor.delta_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T04:56:34.983961+00:00
-- url     : https://prove2.me/submissions/8aa88cb3-914d-4075-ba82-bad62e21cad1

import Mathlib
import Definitions.hex_79.hex_fc.Def_WeilConjectures_Etale_FreeSheafComplement
import Definitions.hex_76.hex_19.Def_WeilConjectures_Etale_TorsorBasic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.Torsor.delta_eq_zero_iff`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian

namespace WeilConjectures.Etale.Torsor

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {C : Type (u + 1)} [Category.{u} C] (J : GrothendieckTopology C)
  [HasSheafify J Ab.{u + 1}] [HasExt.{u + 1} (Sheaf J Ab.{u + 1})]

/-- The connecting class of a section vanishes iff the section lifts -/
theorem _root_.solution {S : ShortComplex (Sheaf J Ab.{u + 1})} (hS : S.ShortExact) {T : C}
    (s : ToType (S.X₃.obj.obj (op T))) :
    delta J hS s = 0 ↔ ∃ x : ToType (S.X₂.obj.obj (op T)), S.g.hom.app (op T) x = s := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ (freeSheaf J T) hS _ (zero_add 1) h
    refine ⟨extFreeZeroEquiv J T S.X₂ y, ?_⟩
    rw [← extFreeZeroEquiv_comp, hy, Equiv.apply_symm_apply]
  · rintro ⟨x, rfl⟩
    have e : (extFreeZeroEquiv J T S.X₃).symm (S.g.hom.app (op T) x) =
        ((extFreeZeroEquiv J T S.X₂).symm x).comp (Ext.mk₀ S.g) (add_zero 0) := by
      apply (extFreeZeroEquiv J T S.X₃).injective
      rw [extFreeZeroEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [delta, e, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]

variable {J}

end WeilConjectures.Etale.Torsor
end

end
