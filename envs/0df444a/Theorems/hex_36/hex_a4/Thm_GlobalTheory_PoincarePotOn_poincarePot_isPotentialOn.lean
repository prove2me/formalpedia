-- Prove2me | Theorems.hex_36.hex_a4.Thm_GlobalTheory_PoincarePotOn_poincarePot_isPotentialOn
-- name    : GlobalTheory.PoincarePotOn.poincarePot_isPotentialOn
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:14:50.382586+00:00
-- url     : https://prove2.me/theorems/36a4ad89-2b20-4f70-8b86-f85b9eff3fda
-- title:
--   Poincare Pot On: poincare Pot is Potential On
-- statement:
--   The Poincare Pot On construction uses the poincare Pot is Potential On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincarePotentialIsPotential.lean#L19-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincarePotentialIsPotential.lean#L19-L50

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_b7.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialSmoothOffDivisorStatement
import Definitions.hex_ff.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincarePotentialIsPotential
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
open GlobalTheory GlobalTheory.PoincarePotOn

theorem GlobalTheory.PoincarePotOn.poincarePot_isPotentialOn : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)
    (K : LocPot X) {m : ℕ} (L : Fin m → LocPot X) (s : Fin m → X → X → ℂ) (D : Fin m → Set X)
    (c : ℝ), IsPotential A K → IsBoundary A L s D →
    IsPotentialOn A (⋃ i, D i)ᶜ (poincarePot K L s c) := by sorry
