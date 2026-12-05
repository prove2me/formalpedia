-- Prove2me | solution 1 for TwoSidedMatching.Statics.lemma_S_5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T00:25:28.584753+00:00
-- url     : https://prove2.me/submissions/0c208aa4-1c74-4685-80e7-85c3c9c6ef17

import Mathlib
import Definitions.hex_06.hex_18.Def_TwoSidedMatching_Statics_Fluid
import Theorems.hex_6f.hex_51.Thm_TwoSidedMatching_Statics_theorem_3
namespace TwoSidedMatching.Statics

/-- Lemma S.5, Supplemental Note p. 4, read with its two-part proof on pp. 4–5. -/
theorem _root_.solution (E : Environment) (T : ℝ)
    (hcontB : ContinuousOn E.fB (Set.Icc E.loB E.hiB))
    (hcontS : ContinuousOn E.fS (Set.Icc E.loS E.hiS))
    (hreg : E.Regular) (hcross : E.loS ≤ E.hiB)
    (hseller : 0 ≤ E.loS) (hT : 0 < T) :
    (∀ lamS lamD₁ lamD₂ : ℝ, 0 < lamS → 0 < lamD₁ → lamD₁ ≤ lamD₂ →
      muStar E lamD₁ lamS T ≤ muStar E lamD₂ lamS T ∧
      fluidValue E lamD₁ lamS T ≤ fluidValue E lamD₂ lamS T) ∧
    (∀ lamD lamS₁ lamS₂ : ℝ, 0 < lamD → 0 < lamS₁ → lamS₁ ≤ lamS₂ →
      muStar E lamD lamS₁ T ≤ muStar E lamD lamS₂ T ∧
      fluidValue E lamD lamS₁ T ≤ fluidValue E lamD lamS₂ T) := by
  first
  | exact ⟨(fun lamS lamD₁ lamD₂ => (fun hh1 => (fun hh2 => (fun hh3 => ⟨(((((((((TwoSidedMatching.Statics.theorem_3 E T hcontB hcontS hreg hcross hseller hT)).1 lamS lamD₁ lamD₂) hh1) hh2) hh3)).2).2).1, (((((((((TwoSidedMatching.Statics.theorem_3 E T hcontB hcontS hreg hcross hseller hT)).1 lamS lamD₁ lamD₂) hh1) hh2) hh3)).2).2).2⟩)))), (fun lamD lamS₁ lamS₂ => (fun hh4 => (fun hh5 => (fun hh6 => ⟨(((((((((TwoSidedMatching.Statics.theorem_3 E T hcontB hcontS hreg hcross hseller hT)).2 lamD lamS₁ lamS₂) hh4) hh5) hh6)).2).2).1, (((((((((TwoSidedMatching.Statics.theorem_3 E T hcontB hcontS hreg hcross hseller hT)).2 lamD lamS₁ lamS₂) hh4) hh5) hh6)).2).2).2⟩))))⟩
  | (intros; exact ⟨(fun lamS lamD₁ lamD₂ => (fun hh1 => (fun hh2 => (fun hh3 => ⟨(((((((((TwoSidedMatching.Statics.theorem_3 E T hcontB hcontS hreg hcross hseller hT)).1 lamS lamD₁ lamD₂) hh1) hh2) hh3)).2).2).1, (((((((((TwoSidedMatching.Statics.theorem_3 E T hcontB hcontS hreg hcross hseller hT)).1 lamS lamD₁ lamD₂) hh1) hh2) hh3)).2).2).2⟩)))), (fun lamD lamS₁ lamS₂ => (fun hh4 => (fun hh5 => (fun hh6 => ⟨(((((((((TwoSidedMatching.Statics.theorem_3 E T hcontB hcontS hreg hcross hseller hT)).2 lamD lamS₁ lamS₂) hh4) hh5) hh6)).2).2).1, (((((((((TwoSidedMatching.Statics.theorem_3 E T hcontB hcontS hreg hcross hseller hT)).2 lamD lamS₁ lamS₂) hh4) hh5) hh6)).2).2).2⟩))))⟩)
  | (apply TwoSidedMatching.Statics.theorem_3 <;> first | assumption | infer_instance)

end TwoSidedMatching.Statics
