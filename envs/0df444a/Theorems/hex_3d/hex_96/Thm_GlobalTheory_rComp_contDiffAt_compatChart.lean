-- Prove2me | Theorems.hex_3d.hex_96.Thm_GlobalTheory_rComp_contDiffAt_compatChart
-- name    : GlobalTheory.rComp_contDiffAt_compatChart
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:35:12.645083+00:00
-- url     : https://prove2.me/theorems/3d96a47f-7099-414b-8606-8bb6d469b85d
-- title:
--   Global Theory: r Comp cont Diff At compat Chart
-- statement:
--   The Global Theory construction uses the r Comp cont Diff At compat Chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryPotentialSmoothOffDivisor.lean#L30-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryPotentialSmoothOffDivisor.lean#L30-L67

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_10.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialSmoothInChartStatement
import Definitions.hex_29.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialSmoothOffDivisor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff Topology
open GlobalTheory

theorem GlobalTheory.rComp_contDiffAt_compatChart {e : ℕ} {X : Type} [TopologicalSpace X]
    (A : FinHolAtlas e X) {m : ℕ} (L : Fin m → LocPot X) (s : Fin m → X → X → ℂ)
    (D : Fin m → Set X) (hB : IsBoundary A L s D) (i : Fin m)
    (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (hψ : IsCompatChart A ψ)
    (z : Fin e → ℂ) (hz : z ∈ ψ.target) (hzD : ψ.symm z ∉ D i) :
    ContDiffAt ℝ ∞ (rComp L s i ∘ ψ.symm) z := by sorry
