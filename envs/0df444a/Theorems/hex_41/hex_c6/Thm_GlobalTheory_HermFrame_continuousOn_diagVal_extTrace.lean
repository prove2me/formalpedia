-- Prove2me | Theorems.hex_41.hex_c6.Thm_GlobalTheory_HermFrame_continuousOn_diagVal_extTrace
-- name    : GlobalTheory.HermFrame.continuousOn_diagVal_extTrace
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:03:01.413267+00:00
-- url     : https://prove2.me/theorems/41c6a7c0-5c61-58e5-8d86-49da4fd223f9
-- title:
--   Herm Frame: continuous On diag Val ext Trace
-- statement:
--   The Herm Frame construction uses the continuous On diag Val ext Trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousOnDiagValExtTrace.lean#L20-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousOnDiagValExtTrace.lean#L20-L46

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_89.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOnDiagValExtTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
noncomputable section
open Set Filter Topology Matrix MeasureTheory
open scoped ContDiff ENNReal ComplexOrder
open GlobalTheory
open GlobalTheory.HermFrame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {m l : Type} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l]

theorem GlobalTheory.HermFrame.continuousOn_diagVal_extTrace {K : E → Matrix (m ⊕ l) (m ⊕ l) ℂ} {W : Set E}
    (hW : IsOpen W) (hK : ∀ v ∈ W, MContDiffAt ∞ K v) (hp : ∀ v ∈ W, (K v).PosDef) (ξ : E) :
    ContinuousOn (fun v => diagVal (extTrace K v) ξ) W := by sorry
