-- Prove2me | Theorems.hex_07.hex_79.Thm_LeanPool_DrossFractionalTriangleDecomposition_edgeNode_flow_sum
-- name    : LeanPool.DrossFractionalTriangleDecomposition.edgeNode_flow_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:24:36.347245+00:00
-- url     : https://prove2.me/theorems/0779c2ae-8c1e-5304-af87-2da3758894dc
-- title:
--   Dross Fractional Triangle Decomposition: edge Node flow sum
-- statement:
--   Conservation gives the signed source excess at each real edge node.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/FlowSaturation.lean#L172-L196
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/FlowSaturation.lean#L172-L196

module
public import Definitions.hex_cd.hex_05.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DrossNetwork
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Definitions.hex_4f.hex_10.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_FlowSaturation
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V]

theorem LeanPool.DrossFractionalTriangleDecomposition.edgeNode_flow_sum (G : SimpleGraph V) [DecidableRel G.Adj] (wΔ : ℝ)
    [Fintype V]
    (hbal : ∑ e ∈ G.edgeFinset, ((triThrough G e : ℝ) * wΔ - 1) = 0)
    (F : Contrib.MaxFlowMinCut.Flow (drossNet G wΔ)) (hF : F.value = demand G wΔ)
    {f₀ : Sym2 V} (hf₀ : f₀ ∈ G.edgeFinset) :
    ∑ e' : Sym2 V, F.f (Ghat.edge f₀) (Ghat.edge e') =
      (triThrough G f₀ : ℝ) * wΔ - 1 := by sorry
