-- Prove2me | Theorems.hex_08.hex_7e.Thm_GlobalTheory_ChernCompare_local_bound
-- name    : GlobalTheory.ChernCompare.local_bound
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:20:32.168326+00:00
-- url     : https://prove2.me/theorems/087e69f7-7bef-4415-b72c-fba1e1d7d5a5
-- title:
--   Chern Compare: local bound
-- statement:
--   The Chern Compare construction uses the local bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormBoundedByPositivePotential.lean#L70-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormBoundedByPositivePotential.lean#L70-L156

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_5f.hex_80.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffMulOfTsupport
import Definitions.hex_03.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormBoundedByPositivePotential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.ChernCompare
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X]

theorem GlobalTheory.ChernCompare.local_bound {A : FinHolAtlas e X} {P Q : LocPot X} (hP : IsPotential A P)
    (hQ : IsPotential A Q) (hQp : IsPosPot A Q) (y0 : X) :
    ∃ j : Fin A.n, ∃ N : Set X, IsOpen N ∧ y0 ∈ N ∧ N ⊆ (A.chart j).source ∧ ∃ C : ℝ, 0 < C ∧
      ∀ y ∈ N, ∀ v, |formAt (A.chart j) P (A.chart j y) v| ≤
        C * formAt (A.chart j) Q (A.chart j y) v := by sorry
