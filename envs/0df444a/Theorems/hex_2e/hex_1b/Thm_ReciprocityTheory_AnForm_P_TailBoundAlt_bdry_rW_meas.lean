-- Prove2me | Theorems.hex_2e.hex_1b.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_bdry_rW_meas
-- name    : ReciprocityTheory.AnForm.P.TailBoundAlt.bdry_rW_meas
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:41:07.211124+00:00
-- url     : https://prove2.me/theorems/2e1bfbee-1517-598f-8ee4-38227124c1ce
-- title:
--   Tail Bound Alt: bdry r W meas
-- statement:
--   The Tail Bound Alt construction uses the bdry r W meas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/TailBoundB.lean#L11-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/TailBoundB.lean#L11-L25

import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_43.hex_88.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas
noncomputable section
open ReciprocityTheory.AnForm.P.TailBoundAlt

theorem ReciprocityTheory.AnForm.P.TailBoundAlt.bdry_rW_meas {e : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : FinHolAtlas e X) (L : LocPot X) (s : X → X → ℂ) (hL : IsPotential A L)
    (hs : IsSection A L s) : MeasurableSet (bdry s) ∧ Measurable (rW L s) := by sorry
