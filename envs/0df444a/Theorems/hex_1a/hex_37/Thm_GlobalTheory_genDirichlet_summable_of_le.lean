-- Prove2me | Theorems.hex_1a.hex_37.Thm_GlobalTheory_genDirichlet_summable_of_le
-- name    : GlobalTheory.genDirichlet_summable_of_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:26:57.994519+00:00
-- url     : https://prove2.me/theorems/1a371740-4ae0-4c35-b13a-f425498c71ee
-- title:
--   Global Theory: gen Dirichlet summable of le
-- statement:
--   The Global Theory construction uses the gen Dirichlet summable of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GenDirichletHasSumIteratedDeriv.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GenDirichletHasSumIteratedDeriv.lean#L13-L19

import Mathlib
import Definitions.hex_5f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_LandauSummableOfExpDirichletSeriesEntire
import Definitions.hex_dd.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenDirichletHasSumIteratedDeriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Complex Classical Filter Topology
open GlobalTheory

theorem GlobalTheory.genDirichlet_summable_of_le {ι : Type} (a l : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hl : ∀ i, 0 ≤ l i) {y : ℝ} (hy : Summable (fun i => a i * Real.exp (-(l i) * y)))
    {z : ℂ} (hz : y ≤ z.re) :
    Summable (fun i => (a i : ℂ) * Complex.exp (-(l i : ℂ) * z)) := by sorry
