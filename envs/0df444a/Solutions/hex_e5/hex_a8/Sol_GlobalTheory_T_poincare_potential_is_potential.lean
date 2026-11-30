-- Prove2me | solution 1 for GlobalTheory.T.poincare_potential_is_potential
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:44:47.258685+00:00
-- url     : https://prove2.me/submissions/cfe85bce-d4e9-4214-8901-bb86cc9cd3b5

import Mathlib
import Definitions.hex_ff.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincarePotentialIsPotential
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_2a.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincarePotentialIsPotentialStatement
import Theorems.hex_36.hex_a4.Thm_GlobalTheory_PoincarePotOn_poincarePot_isPotentialOn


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
theorem _root_.solution : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) (K : LocPot X) {m : ℕ} (L : Fin m → LocPot X) (s : Fin m → X → X → ℂ) (D : Fin m → Set X) (c : ℝ), IsPotential A K → IsBoundary A L s D → IsPotentialOn A (⋃ i, D i)ᶜ (poincarePot K L s c) := by
  first | exact @GlobalTheory.PoincarePotOn.poincarePot_isPotentialOn | exact GlobalTheory.PoincarePotOn.poincarePot_isPotentialOn | (intros; apply GlobalTheory.PoincarePotOn.poincarePot_isPotentialOn <;> assumption)
end _root_.GlobalTheory.T
