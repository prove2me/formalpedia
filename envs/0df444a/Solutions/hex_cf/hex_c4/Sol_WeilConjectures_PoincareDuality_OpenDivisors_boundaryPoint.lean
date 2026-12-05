-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.OpenDivisors.boundaryPoint
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:24:17.840375+00:00
-- url     : https://prove2.me/submissions/f4cab875-17d7-47b6-9c4b-e1375ad30a87

import Mathlib
import Definitions.hex_c2.hex_05.Def_WeilConjectures_PoincareDuality_CurveDualityOpenDivisors

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.OpenDivisors.boundaryPoint`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry AlgebraicCurve Opposite FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.OpenDivisors

set_option backward.isDefEq.respectTransparency.types false

section Quotient

variable {K : Type} [Field K] [IsAlgClosed K] {U : Scheme.{0}}
  [IsIntegral U] [CompactSpace U] (d : U ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 d]
  [Algebra (RatFunc K) U.functionField] [FiniteDimensional (RatFunc K) U.functionField]

variable {X : Scheme.{0}} [IsIntegral X] [CompactSpace X] (c : X ⟶ Spec (.of K))
  [SmoothOfRelativeDimension 1 c] [IsProper c] (j : U ⟶ X) [IsOpenImmersion j]

end Quotient

section Boundary

variable {K : Type} [Field K] [IsAlgClosed K] {X Z : Scheme.{0}} [IsIntegral X]
  (c : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (i : Z ⟶ X) [IsClosedImmersion i]

/-- A nonempty boundary has a point outside the open -/
theorem _root_.solution [Nonempty (openCompl i).toScheme] [Nonempty Z] :
    ∃ x : Points c, ∀ u, point c (jCompl i) u ≠ x := by
  let z := Classical.arbitrary Z
  have hne : i z ≠ genericPoint X := by
    intro he
    have hm : genericPoint X ∈ openCompl i := genericPoint_mem
    exact (show genericPoint X ∉ Set.range i from hm) ⟨z, he⟩
  have hclosed := (TraceFormula.Finiteness.isClosed_or_eq_genericPoint c (i z)).resolve_right hne
  haveI : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  let x := (pointEquivClosedPoint c).symm ⟨i z, hclosed⟩
  let t : Points c := ⟨x.val, by
    change (x.val ≫ 𝟙 X) ≫ c = 𝟙 _
    rw [Category.comp_id]
    exact x.property⟩
  have ht : t.val default = i z := by
    have he : toSection c t = x := rfl
    rw [← pointEquiv_toSection c t, he, Equiv.apply_symm_apply]
  refine ⟨t, fun u he => ?_⟩
  have h := congrArg (fun a : Points c => a.val (default : Spec (.of K))) he
  change (jCompl i) (u.val default) = t.val default at h
  exact (u.val default).property ⟨z, ht.symm.trans h.symm⟩

end Boundary

end WeilConjectures.PoincareDuality.OpenDivisors
end

end
