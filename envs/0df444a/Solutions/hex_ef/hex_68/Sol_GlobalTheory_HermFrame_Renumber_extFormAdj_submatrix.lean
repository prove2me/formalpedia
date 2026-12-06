-- Prove2me | solution 1 for GlobalTheory.HermFrame.Renumber.extFormAdj_submatrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:26:05.613956+00:00
-- url     : https://prove2.me/submissions/3fe817ca-dd62-436d-a995-95a4d39e5e5f

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_d7.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtTraceSubmatrixSumMap
import Theorems.hex_fa.hex_9c.Thm_GlobalTheory_HermFrame_Renumber_subGram_submatrix
import Theorems.hex_d3.hex_42.Thm_GlobalTheory_HermFrame_Renumber_quotGram_submatrix
import Theorems.hex_cc.hex_b8.Thm_GlobalTheory_HermFrame_Renumber_adj_submatrix
import Theorems.hex_4f.hex_42.Thm_GlobalTheory_HermFrame_Renumber_extForm_submatrix
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.CurveDens GlobalTheory.Cartier
open scoped ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HermFrame GlobalTheory.HermFrame.Renumber
open Matrix
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
variable {m l m' l' : Type} [Fintype m] [Fintype l] [Fintype m'] [Fintype l'] [DecidableEq m]
  [DecidableEq l] [DecidableEq m'] [DecidableEq l']
namespace GlobalTheory.HermFrame.Renumber
theorem _root_.solution (e : m' ≃ m) (f : l' ≃ l) (K : E → Matrix (m ⊕ l) (m ⊕ l) ℂ) (z ξ : E) :
    extFormAdj (fun x => (K x).submatrix (Sum.map e f) (Sum.map e f)) z ξ =
      (extFormAdj K z ξ).submatrix f e := by
  rw [extFormAdj, extFormAdj, extForm_submatrix, quotGram_submatrix, subGram_submatrix, adj_submatrix]
end GlobalTheory.HermFrame.Renumber
