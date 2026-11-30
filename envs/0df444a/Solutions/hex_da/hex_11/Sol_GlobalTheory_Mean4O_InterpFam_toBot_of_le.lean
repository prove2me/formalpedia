-- Prove2me | solution 1 for GlobalTheory.Mean4O.InterpFam.toBot_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:48:08.20965+00:00
-- url     : https://prove2.me/submissions/bdfb4366-b47c-4018-ab99-98ff495d2e2d

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_a2.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwiceDifferentiableOfPotential

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.InterpFam
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}
namespace GlobalTheory.Mean4O.InterpFam
theorem _root_.solution {Z : Set X} {r u : X → ℝ} (hr : ∀ x, x ∉ Z → Real.exp 1 ≤ r x) (hb : ToBot Z fun x => -r x)
    {c : ℝ} (hc : 0 < c) (hu : ∀ x, x ∉ Z → u x ≤ -(c * Real.log (r x))) : ToBot Z u := by
  intro a
  refine (closure_mono ?_).trans (hb (Real.exp (a / c)))
  rintro x ⟨hx, hxa⟩
  refine ⟨hx, neg_le_neg ?_⟩
  have h0 : 0 < r x := (Real.exp_pos 1).trans_le (hr x hx)
  rw [← Real.log_le_iff_le_exp h0, le_div_iff₀ hc]
  linarith [hu x hx]
end GlobalTheory.Mean4O.InterpFam
