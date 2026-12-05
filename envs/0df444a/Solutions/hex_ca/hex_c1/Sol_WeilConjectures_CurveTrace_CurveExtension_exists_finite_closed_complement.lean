-- Prove2me | solution 1 for WeilConjectures.CurveTrace.CurveExtension.exists_finite_closed_complement
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:11:23.03792+00:00
-- url     : https://prove2.me/submissions/b2a9f431-f1e2-46f7-b19e-8729b2d7c9ff

import Mathlib
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Theorems.hex_0c.hex_be.Thm_AlgebraicCurve_finite_compl_of_isOpen

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.CurveExtension.exists_finite_closed_complement`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicCurve

namespace WeilConjectures.CurveTrace.CurveExtension

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k]

/-- The complement of a nonempty open of a proper curve is finite -/
theorem _root_.solution
    (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
    (U : X.Opens) (hU : Nonempty U) :
    ∃ (Z : Scheme.{0}) (i : Z ⟶ X), IsClosedImmersion i ∧
      Set.range i = (U : Set X)ᶜ ∧ IsFinite (i ≫ c) := by
  let K : TopologicalSpace.Closeds X := ⟨(U : Set X)ᶜ, U.isOpen.isClosed_compl⟩
  let I := Scheme.IdealSheafData.vanishingIdeal K
  let i := I.subschemeι
  have hi : Set.range i = (U : Set X)ᶜ := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hfin : (U : Set X)ᶜ |>.Finite :=
    AlgebraicCurve.finite_compl_of_isOpen c U (by obtain ⟨u⟩ := hU; exact ⟨u.val, u.2⟩)
  have : Finite {x : X // x ∈ (U : Set X)ᶜ} := hfin.to_subtype
  have : Finite I.subscheme := Finite.of_injective
    (fun z => (⟨i z, hi ▸ Set.mem_range_self z⟩ : {x : X // x ∈ (U : Set X)ᶜ}))
    (fun _ _ h => i.isClosedEmbedding.injective (congrArg Subtype.val h))
  have : LocallyQuasiFinite (i ≫ c) :=
    LocallyQuasiFinite.of_finite_preimage_singleton _ fun _ => Set.toFinite _
  have : IsFinite (i ≫ c) := IsFinite.of_isProper_of_locallyQuasiFinite _
  exact ⟨I.subscheme, i, inferInstance, hi, inferInstance⟩

variable [PerfectField k] [Infinite k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsSeparated c]

end WeilConjectures.CurveTrace.CurveExtension
end

end
