-- Prove2me | Theorems.hex_17.hex_f7.Thm_GlobalTheory_PoincSmooth_continuousOn_of_holoOn
-- name    : GlobalTheory.PoincSmooth.continuousOn_of_holoOn
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:53:43.955597+00:00
-- url     : https://prove2.me/theorems/17f76cbe-a0f0-408b-96d1-93f448cad92c
-- title:
--   Poinc Smooth: continuous On of holo On
-- statement:
--   The Poinc Smooth construction uses the continuous On of holo On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothOnNhdOffBoundary.lean#L9-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothOnNhdOffBoundary.lean#L9-L20

import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_3d.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOnNhdOffBoundary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal
open GlobalTheory GlobalTheory.PoincSmooth
open scoped ContDiff

theorem GlobalTheory.PoincSmooth.continuousOn_of_holoOn {d : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas d X)
    {U : Set X} {g : X → ℂ} (hg : A.HoloOn U g) : ContinuousOn g U := by sorry
