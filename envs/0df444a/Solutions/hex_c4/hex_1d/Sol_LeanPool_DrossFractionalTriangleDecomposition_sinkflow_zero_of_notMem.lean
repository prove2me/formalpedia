-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.sinkflow_zero_of_notMem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:25:14.222506+00:00
-- url     : https://prove2.me/submissions/cc323c97-4fde-4d6f-8532-f2eb79b1bde2

module
public import Definitions.hex_cd.hex_05.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DrossNetwork
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Definitions.hex_4f.hex_10.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_FlowSaturation
public import Theorems.hex_65.hex_8c.Thm_LeanPool_DrossFractionalTriangleDecomposition_k4pair_symm
public import Theorems.hex_47.hex_9b.Thm_LeanPool_DrossFractionalTriangleDecomposition_not_K4pair_of_notMem
public import Theorems.hex_39.hex_4d.Thm_Contrib_MaxFlowMinCut_mem_reachableSet
public import Theorems.hex_cc.hex_f5.Thm_LeanPool_DrossFractionalTriangleDecomposition_sum_Ghat
public import Theorems.hex_cf.hex_36.Thm_LeanPool_DrossFractionalTriangleDecomposition_triThrough_eq_zero_of_notMem
attribute [local simp] Contrib.MaxFlowMinCut.mem_reachableSet



set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj] (wΔ : ℝ)
    [Fintype V]
    (F : Contrib.MaxFlowMinCut.Flow (drossNet G wΔ)) {e : Sym2 V} (he : e ∉ G.edgeFinset) :
    F.f (Ghat.edge e) Ghat.snk = 0 := by
  have hT0 : triThrough G e = 0 := triThrough_eq_zero_of_notMem G he
  have hk0 : ∀ e' : Sym2 V, F.f (Ghat.edge e) (Ghat.edge e') = 0 := by
    intro e'
    have hle : F.f (Ghat.edge e) (Ghat.edge e') ≤ 0 := by
      have := F.capacitated (Ghat.edge e) (Ghat.edge e')
      simp only [drossNet, dcap, if_neg (not_K4pair_of_notMem G he e')] at this
      exact this
    have hge : F.f (Ghat.edge e') (Ghat.edge e) ≤ 0 := by
      have := F.capacitated (Ghat.edge e') (Ghat.edge e)
      simp only [drossNet, dcap,
        if_neg
          (fun hp => not_K4pair_of_notMem G he e' ((k4pair_symm G e' e).mp hp))] at this
      exact this
    have hsk := F.skew (Ghat.edge e) (Ghat.edge e')
    linarith
  have hsrc0 : F.f (Ghat.edge e) Ghat.src = 0 := by
    have hle : F.f Ghat.src (Ghat.edge e) ≤ 0 := by
      have := F.capacitated Ghat.src (Ghat.edge e)
      simp only [drossNet, dcap, hT0, Nat.cast_zero, zero_mul, zero_sub] at this
      rwa [max_eq_right (by norm_num)] at this
    have hge : F.f (Ghat.edge e) Ghat.src ≤ 0 := F.capacitated (Ghat.edge e) Ghat.src
    have hsk := F.skew Ghat.src (Ghat.edge e)
    linarith
  have hsnkge : 0 ≤ F.f (Ghat.edge e) Ghat.snk := by
    have hge : F.f Ghat.snk (Ghat.edge e) ≤ 0 := F.capacitated Ghat.snk (Ghat.edge e)
    have hsk := F.skew Ghat.snk (Ghat.edge e)
    linarith
  have hcons := F.conserved (Ghat.edge e) (by simp [drossNet]) (by simp [drossNet])
  rw [sum_Ghat (fun v => F.f (Ghat.edge e) v), Finset.sum_eq_zero (fun e' _ => hk0 e'),
    hsrc0, add_zero, zero_add] at hcons
  linarith
end LeanPool.DrossFractionalTriangleDecomposition
