-- Prove2me | solution 1 for GlobalTheory.T.base_function_value_at_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:16:11.874643+00:00
-- url     : https://prove2.me/submissions/eb71cd71-fb3b-4926-9291-16ef401a6927

import Mathlib
import Definitions.hex_28.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseFunctionValueAtPoint
import Definitions.hex_f7.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TransPtBase
import Definitions.hex_75.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseFunctionValueAtPointStatement
import Theorems.hex_24.hex_4d.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_isValueAt_of_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.CovGraph
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) (N j : ℕ) (M : FlagModel y Ψ N j) (z : (Σ k, ι k) → ℂ) (s : M.Ω), z ∈ mcPts (mCoordIdeal y) → basePart M.blk z ∈ mcPts (mCoordIdeal M.x) → RegAt M.x (mCoordIdeal (basePart M.blk z)) s → IsValueAt y (algebraMap M.Ω Φ s) z (valAt M.x s (basePart M.blk z)) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.PB.CovGraph.isValueAt_of_base | exact GlobalTheory.CompanionTheory.Ar.PB.CovGraph.isValueAt_of_base | (intros; apply GlobalTheory.CompanionTheory.Ar.PB.CovGraph.isValueAt_of_base <;> assumption)
end _root_.GlobalTheory.T
