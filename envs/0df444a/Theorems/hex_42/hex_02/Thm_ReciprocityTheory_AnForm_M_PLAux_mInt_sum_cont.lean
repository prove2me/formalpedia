-- Prove2me | Theorems.hex_42.hex_02.Thm_ReciprocityTheory_AnForm_M_PLAux_mInt_sum_cont
-- name    : ReciprocityTheory.AnForm.M.PLAux.mInt_sum_cont
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:41:08.700132+00:00
-- url     : https://prove2.me/theorems/4202d760-fc5c-5b3d-8eed-544f44e2687f
-- title:
--   PLAux: m Int sum cont
-- statement:
--   The PLAux construction uses the m Int sum cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PotentialTheory/MIntSumCont.lean#L46-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PotentialTheory/MIntSumCont.lean#L46-L62

import Definitions.hex_a6.hex_40.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsCompatChartChart
import Definitions.hex_c1.hex_8d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_SNCAtlas
import Definitions.hex_d2.hex_07.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MIntSumCont
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.M.PLAux
open MeasureTheory FinHolAtlas Filter Topology
open ReciprocityTheory.AnForm.A (hypInclAt densHypAt)
open scoped ContDiff
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]

theorem ReciprocityTheory.AnForm.M.PLAux.mInt_sum_cont {e' : ℕ} {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    (A : FinHolAtlas e' Y) (Φ : Fin e' → LocPot Y) (hΦ : ∀ i, IsPotential A (Φ i)) {ι : Type}
    (s : Finset ι) (f : ι → Y → ℝ) (hf : ∀ j, Continuous (f j)) :
    mInt A Φ (fun p => ∑ j ∈ s, f j p) = ∑ j ∈ s, mInt A Φ (f j) := by sorry
