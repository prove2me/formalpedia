-- Prove2me | Theorems.hex_40.hex_b5.Thm_GlobalTheory_T_monge_ampere_measure_finite
-- name    : GlobalTheory.T.monge_ampere_measure_finite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:54:31.887046+00:00
-- url     : https://prove2.me/theorems/40b570a3-a99f-43e2-91ac-5a782eeb79b5
-- title:
--   T: monge ampere measure finite
-- statement:
--   The T construction uses the monge ampere measure finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MongeAmpereMeasureFiniteStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MongeAmpereMeasureFiniteStatement.lean#L8-L9

import Mathlib
import Definitions.hex_48.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MongeAmpereMeasureFinite
import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_51.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MongeAmpereMeasureFiniteStatement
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

theorem GlobalTheory.T.monge_ampere_measure_finite : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] (A : FinHolAtlas e X) (Φ : Fin e → LocPot X) (O : Set X), IsOpen O → (∀ (j : Fin A.n) (x : X), x ∈ (A.chart j).source → ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∫⁻ y in (A.chart j).target ∩ (A.chart j).symm ⁻¹' (V ∩ O), ENNReal.ofReal (locDens A Φ j y) < ⊤) → maMeasure A Φ O < ⊤ := by sorry
