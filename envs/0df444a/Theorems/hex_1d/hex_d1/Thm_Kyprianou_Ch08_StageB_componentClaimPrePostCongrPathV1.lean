-- Prove2me | Theorems.hex_1d.hex_d1.Thm_Kyprianou_Ch08_StageB_componentClaimPrePostCongrPathV1
-- name    : Kyprianou.Ch08.StageB.componentClaimPrePostCongrPathV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:53:59.579857+00:00
-- url     : https://prove2.me/theorems/1dd1096a-1d5b-5cdb-9bcd-fb3b4bcc9274
-- title:
--   Component Claim Pre Post Congr Path
-- statement:
--   The stated exact supporting identity for competing spectrally negative Lévy components.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal BigOperators Classical Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.componentClaimPrePostCongrPathV1 {Ω : Type} (n : ℕ) (C C' : CompetingRiskPathData Ω n) (i : Fin n)
    (x : ℝ) (A : Set (ℝ × ℝ)) (w : Ω)
    (hT : ∀ t, C.total t w = C'.total t w) (hI : ∀ t, C.component i t w = C'.component i t w) :
    ComponentClaimPrePost n C i x A w ↔ ComponentClaimPrePost n C' i x A w := by sorry
