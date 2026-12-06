-- Prove2me | solution 1 for WeilConjectures.TraceFormula.ModEll.finite_H_succ_of_shortExact
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T13:44:24.986075+00:00
-- url     : https://prove2.me/submissions/62e41d1b-c074-4414-907a-ba66edda71d8

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_03.hex_b2.Def_WeilConjectures_Etale_LongExact
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_89.hex_a8.Def_WeilConjectures_TraceFormula_CorollaryModEllFinGood

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.ModEll.finite_H_succ_of_shortExact`

SGA 4, Exp. XIV, 1.7 (long exact cohomology sequence). Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes
it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite
  FiniteFields.Etale DerivedCategory

namespace WeilConjectures.TraceFormula.ModEll

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Leray

variable {X Y : Scheme.{0}} (f : Y ⟶ X)

end Leray

section Shift

variable {X : Scheme.{0}} {S : ShortComplex (SmallEtaleAbelianSheaf X)} (hS : S.ShortExact)

include hS in
/-- **Degree shift for finiteness** (SGA 4 XIV 1.7): for `0 → F → G → C → 0` exact, if `H^q(C)` and `H^{q+1}(G)` are
finite then so is `H^{q+1}(F)`, by exactness of `H^q(C) → H^{q+1}(F) → H^{q+1}(G)`. -/
theorem _root_.solution (q : ℕ) (h₃ : Finite (S.X₃.H q)) (h₂ : Finite (S.X₂.H (q + 1))) :
    Finite (S.X₁.H (q + 1)) := by
  have hex : Function.Exact (bdry hS q) (Sheaf.H.map S.f (q + 1)) := by
    intro x
    constructor
    · intro hx
      rw [Sheaf.H.map_apply] at hx
      obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ _ hS x hx rfl
      exact ⟨y, hy⟩
    · rintro ⟨y, rfl⟩
      change Sheaf.H.map S.f (q + 1) (y.comp hS.extClass rfl) = 0
      rw [Sheaf.H.map_apply, Ext.comp_assoc_of_third_deg_zero, hS.extClass_comp, Ext.comp_zero]
  exact finite_of_exact hex

end Shift

end WeilConjectures.TraceFormula.ModEll
