-- Prove2me | solution 1 for WeilConjectures.GaloisCohomology.isZero_quotient_iff
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:29:52.701197+00:00
-- url     : https://prove2.me/submissions/4d102195-7419-429c-bd0d-b4e61a86b323

import Mathlib
import Definitions.hex_9c.hex_75.Def_WeilConjectures_GaloisCohomology_Galois

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.GaloisCohomology.isZero_quotient_iff`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory Limits Additive Rep

namespace WeilConjectures.GaloisCohomology

variable {F E : Type} [Field F] [Field E] [Algebra F E]

section Transport

/-- Cohomology of the quotient on invariant units is that of the fixed field -/
theorem _root_.solution [FiniteDimensional F E] [IsGalois F E] (H : Subgroup Gal(E/F))
    [H.Normal] (n : ℕ) :
    IsZero (groupCohomology ((Rep.ofAlgebraAutOnUnits F E).quotientToInvariants H) n) ↔
      IsZero (groupCohomology (Rep.ofAlgebraAutOnUnits F (IntermediateField.fixedField H)) n) := by
  let e := groupCohomology.mapIso (IsGalois.normalAutEquivQuotient H)
    (B := (Rep.ofAlgebraAutOnUnits F E).quotientToInvariants H)
    (A := Rep.ofAlgebraAutOnUnits F (IntermediateField.fixedField H)) (invariantsEquiv H)
    (fun q ↦ by
      induction q using QuotientGroup.induction_on with | H σ =>
      ext v
      apply toMul.injective
      apply Units.ext
      apply Subtype.ext
      change σ ((toMul v.1 : Eˣ) : E) =
        ((AlgEquiv.restrictNormal σ (IntermediateField.fixedField H))
          ⟨_, mem_fixedField_of_invariants H v⟩ : E)
      exact (AlgEquiv.restrictNormal_commutes σ _
        (⟨_, mem_fixedField_of_invariants H v⟩ : IntermediateField.fixedField H)).symm) n
  exact ⟨fun h ↦ h.of_iso e.symm, fun h ↦ h.of_iso e⟩

end Transport

end WeilConjectures.GaloisCohomology
end

end
