-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.flow_zero_off_k4pair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:24:54.834981+00:00
-- url     : https://prove2.me/submissions/adf30848-779e-4e94-9e2c-34bfd2125c29

module
public import Definitions.hex_4f.hex_10.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_FlowSaturation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Definitions.hex_22.hex_be.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DoubleCount
public import Theorems.hex_39.hex_4d.Thm_Contrib_MaxFlowMinCut_mem_reachableSet
public import Theorems.hex_65.hex_8c.Thm_LeanPool_DrossFractionalTriangleDecomposition_k4pair_symm
attribute [local simp] Contrib.MaxFlowMinCut.mem_reachableSet



set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj]
    (wΔ : ℝ) (F : Contrib.MaxFlowMinCut.Flow (drossNet G wΔ))
    (x y : Sym2 V) (hxy : ¬ K4pair G x y) :
    F.f (Ghat.edge x) (Ghat.edge y) = 0 := by
  have hle : F.f (Ghat.edge x) (Ghat.edge y) ≤ 0 := by
    have h := F.capacitated (Ghat.edge x) (Ghat.edge y)
    simp only [drossNet, dcap, if_neg hxy] at h
    exact h
  have hge : F.f (Ghat.edge y) (Ghat.edge x) ≤ 0 := by
    have h := F.capacitated (Ghat.edge y) (Ghat.edge x)
    simp only [drossNet, dcap,
      if_neg (fun hp => hxy ((k4pair_symm G y x).mp hp))] at h
    exact h
  have hsk := F.skew (Ghat.edge x) (Ghat.edge y)
  linarith
end LeanPool.DrossFractionalTriangleDecomposition
