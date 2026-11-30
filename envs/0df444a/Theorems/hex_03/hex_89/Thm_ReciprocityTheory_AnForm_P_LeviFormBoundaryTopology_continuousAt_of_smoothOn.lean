-- Prove2me | Theorems.hex_03.hex_89.Thm_ReciprocityTheory_AnForm_P_LeviFormBoundaryTopology_continuousAt_of_smoothOn
-- name    : ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology.continuousAt_of_smoothOn
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:39:32.415837+00:00
-- url     : https://prove2.me/theorems/038938f3-c930-4dfe-ab6c-50185925dd11
-- title:
--   Levi Form Boundary Topology: continuous At of smooth On
-- statement:
--   The Levi Form Boundary Topology construction uses the continuous At of smooth On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/TailCutA.lean#L31-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/TailCutA.lean#L31-L41

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_8b.hex_a1.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCutA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section

theorem ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology.continuousAt_of_smoothOn {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)
    {U : Set X} (hU : IsOpen U) {g : X → ℝ} (hg : A.SmoothOn U g) {y : X} (hy : y ∈ U) :
    ContinuousAt g y := by sorry
