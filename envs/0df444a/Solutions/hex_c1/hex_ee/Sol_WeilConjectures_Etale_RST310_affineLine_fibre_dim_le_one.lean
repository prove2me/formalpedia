-- Prove2me | solution 1 for WeilConjectures.Etale.RST310.affineLine_fibre_dim_le_one
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T22:46:37.082909+00:00
-- url     : https://prove2.me/submissions/a0a92c10-a6a7-4e89-bf22-8491c55dee35

import Mathlib
import Definitions.hex_ba.hex_31.Def_WeilConjectures_TraceFormula_CorollaryNoetherProjMain
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.RST310.affineLine_fibre_dim_le_one`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine

namespace WeilConjectures.Etale

namespace RST310

/-- Fibres of $\mathbb A^1_A\to\operatorname{Spec}A$ have dimension at most one -/
theorem _root_.solution (A : Type) [CommRing A] (s : Spec (.of A)) :
    topologicalKrullDim ↥((P1.ιU A ≫ P1.π A).base ⁻¹' {s}) ≤ ((1 : ℕ) : WithBot ℕ∞) := by
  haveI : SmoothOfRelativeDimension 1 (P1.ιU A ≫ P1.π A) := by
    simpa only [Nat.zero_add] using
      (inferInstance : SmoothOfRelativeDimension (0 + 1) (P1.ιU A ≫ P1.π A))
  by_cases h : ((P1.ιU A ≫ P1.π A).base ⁻¹' {s}).Nonempty
  · exact le_of_eq (SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_eq _ 1 s h)
  · have : IsEmpty (TopologicalSpace.IrreducibleCloseds ↥((P1.ιU A ≫ P1.π A).base ⁻¹' {s})) :=
      ⟨fun T ↦ by
        obtain ⟨x, _⟩ := T.isIrreducible'.nonempty
        exact h ⟨x.val, x.property⟩⟩
    rw [topologicalKrullDim, Order.krullDim_eq_bot]
    exact bot_le

end RST310

open RST310

end WeilConjectures.Etale
end

end
