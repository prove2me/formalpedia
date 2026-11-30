-- Prove2me | Theorems.hex_3b.hex_d0.Thm_GlobalTheory_poincare_twoSided
-- name    : GlobalTheory.poincare_twoSided
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:34:19.940339+00:00
-- url     : https://prove2.me/theorems/3bd059e3-66d8-5a5b-896b-2f03089f5253
-- title:
--   Global Theory: poincare two Sided
-- statement:
--   The Global Theory construction uses the poincare two Sided property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincareFormBoundOfDdc.lean#L21-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincareFormBoundOfDdc.lean#L21-L72

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_6d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormLogPotentialFormulaStatement
import Definitions.hex_10.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialSmoothInChartStatement
import Definitions.hex_b7.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialSmoothOffDivisorStatement
import Definitions.hex_21.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareFormBoundOfDdc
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
open GlobalTheory

theorem GlobalTheory.poincare_twoSided : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)
    (K : LocPot X) {m : ℕ} (L : Fin m → LocPot X) (s : Fin m → X → X → ℂ) (D : Fin m → Set X)
    (Kc c : ℝ), IsPotential A K → IsBoundary A L s D → 0 < Kc →
    (∀ (i : Fin m) (ψ : OpenPartialHomeomorph X (Fin e → ℂ)), IsCompatChart A ψ →
      ∀ z ∈ ψ.target, ψ.symm z ∉ ⋃ j, D j → ∀ w, |ddcAt ψ (rComp L s i) z w| ≤ Kc * formAt ψ K z w) →
    (∀ ψ : OpenPartialHomeomorph X (Fin e → ℂ), IsCompatChart A ψ → ∀ z ∈ ψ.target, ∀ w,
      0 ≤ formAt ψ K z w) →
    0 < c → 2 * c * m * Kc ≤ Real.exp 1 → TwoSided A K L s D c := by sorry
