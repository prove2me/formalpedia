-- Prove2me | solution 1 for GlobalTheory.T.boundary_potential_smooth_off_divisor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:09:46.786358+00:00
-- url     : https://prove2.me/submissions/9819ba46-9ff9-4788-b0c7-f7bcaba9cf7b

import Mathlib
import Definitions.hex_29.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialSmoothOffDivisor
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_b7.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialSmoothOffDivisorStatement
import Theorems.hex_3d.hex_96.Thm_GlobalTheory_rComp_contDiffAt_compatChart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) {m : ℕ} (L : Fin m → LocPot X) (s : Fin m → X → X → ℂ) (D : Fin m → Set X), IsBoundary A L s D → ∀ (i : Fin m) (ψ : OpenPartialHomeomorph X (Fin e → ℂ)), IsCompatChart A ψ → ∀ z ∈ ψ.target, ψ.symm z ∉ D i → ContDiffAt ℝ ∞ (rComp L s i ∘ ψ.symm) z := by
  first | exact @GlobalTheory.rComp_contDiffAt_compatChart | exact GlobalTheory.rComp_contDiffAt_compatChart | (intros; apply GlobalTheory.rComp_contDiffAt_compatChart <;> assumption)
end _root_.GlobalTheory.T
