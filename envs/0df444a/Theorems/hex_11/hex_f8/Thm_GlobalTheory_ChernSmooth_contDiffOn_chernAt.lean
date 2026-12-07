-- Prove2me | Theorems.hex_11.hex_f8.Thm_GlobalTheory_ChernSmooth_contDiffOn_chernAt
-- name    : GlobalTheory.ChernSmooth.contDiffOn_chernAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T19:18:56.230234+00:00
-- url     : https://prove2.me/theorems/11f86f0a-a14d-5200-afa1-5fc87e11f5b6
-- title:
--   Chern Smooth: cont Diff On chern At
-- statement:
--   The Chern Smooth construction uses the cont Diff On chern At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnChernFormOfGramMatrixAtCoefficients.lean#L47-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnChernFormOfGramMatrixAtCoefficients.lean#L47-L65

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_9d.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnChernFormOfGramMatrixAtCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix Filter Topology
open GlobalTheory.HermFrame GlobalTheory.CxForm
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec chernPoly curvPoly)
open scoped ContDiff ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.ChernSmooth

theorem GlobalTheory.ChernSmooth.contDiffOn_chernAt : ∀ {n : ℕ} {r : Type} [Fintype r] [DecidableEq r] (H : V n → Matrix r r ℂ) (s : Set (V n)), IsOpen s → (∀ a b, ContDiffOn ℝ ∞ (fun v => H v a b) s) → (∀ v ∈ s, IsUnit (H v).det) → ∀ (j : ℕ) (S : Finset (Fin (n + n))), ContDiffOn ℝ ∞ (fun v => (bas n).repr (chernAt H v j : Alt n) S) s := by sorry
