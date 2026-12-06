-- Prove2me | solution 1 for GlobalTheory.HermFrame.Renumber.adj_submatrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:13:57.353577+00:00
-- url     : https://prove2.me/submissions/ed52b846-1eea-4127-b150-7b84ba5fd67e

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_d7.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtTraceSubmatrixSumMap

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
theorem _root_.solution {a b a' b' : Type} [Fintype a] [Fintype b] [Fintype a'] [Fintype b']
    [DecidableEq a] [DecidableEq a'] (e : a' ≃ a) (f : b' ≃ b)
    (H : Matrix a a ℂ) (K : Matrix b b ℂ) (T : Matrix b a ℂ) :
    adj (H.submatrix e e) (K.submatrix f f) (T.submatrix f e) = (adj H K T).submatrix e f := by
  rw [adj, adj, transpose_submatrix, transpose_submatrix, conjTranspose_submatrix,
    inv_submatrix_equiv, submatrix_mul_equiv, submatrix_mul_equiv]
end GlobalTheory.HermFrame.Renumber
