-- Prove2me | Theorems.hex_3e.hex_87.Thm_GlobalTheory_TubeDeriv_Jet_sum
-- name    : GlobalTheory.TubeDeriv.Jet.sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:39:52.034825+00:00
-- url     : https://prove2.me/theorems/3e870cd4-0ffe-5e09-a05b-6cd34e48897a
-- title:
--   Jet: sum
-- statement:
--   The Jet construction uses the sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryTubeProductChartHasStrictFDerivAtEntry.lean#L42-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryTubeProductChartHasStrictFDerivAtEntry.lean#L42-L45

import Mathlib
import Definitions.hex_20.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlkExt
import Definitions.hex_f3.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryTubeProductChartHasStrictFDerivAtEntry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.Tube
open scoped InnerProductSpace ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.TubeDeriv
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem GlobalTheory.TubeDeriv.Jet.sum {ι : Type} [Fintype ι] {f : ι → E → ℂ} {a : ι → ℂ} {d : ι → E → ℂ}
    (h : ∀ i, Jet (f i) (a i) (d i)) : Jet (fun x => ∑ i, f i x) (∑ i, a i) (fun v => ∑ i, d i v) := by sorry
