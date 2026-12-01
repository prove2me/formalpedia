-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.sink_saturated
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:25:40.341261+00:00
-- url     : https://prove2.me/submissions/153b6472-1235-4fc3-b6b2-f4226351b22a

module
public import Definitions.hex_cd.hex_05.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DrossNetwork
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Definitions.hex_4f.hex_10.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_FlowSaturation
public import Theorems.hex_c4.hex_1d.Thm_LeanPool_DrossFractionalTriangleDecomposition_sinkflow_zero_of_notMem
public import Theorems.hex_72.hex_a6.Thm_LeanPool_DrossFractionalTriangleDecomposition_value_eq_sink_sum


set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj] (wΔ : ℝ)
    [Fintype V]
    (hbal : ∑ e ∈ G.edgeFinset, ((triThrough G e : ℝ) * wΔ - 1) = 0)
    (F : Contrib.MaxFlowMinCut.Flow (drossNet G wΔ)) (hF : F.value = demand G wΔ) :
    ∀ e ∈ G.edgeFinset,
      F.f (Ghat.edge e) Ghat.snk = max (1 - (triThrough G e : ℝ) * wΔ) 0 := by
  have hle : ∀ e : Sym2 V, F.f (Ghat.edge e) Ghat.snk ≤
      max (1 - (triThrough G e : ℝ) * wΔ) 0 :=
    fun e => F.capacitated (Ghat.edge e) Ghat.snk
  have hcap : ∑ e ∈ G.edgeFinset, max (1 - (triThrough G e : ℝ) * wΔ) 0 =
      demand G wΔ := by
    rw [demand]
    have hpt : ∀ e, max (1 - (triThrough G e : ℝ) * wΔ) 0 =
        max ((triThrough G e : ℝ) * wΔ - 1) 0 +
          (1 - (triThrough G e : ℝ) * wΔ) := by
      intro e
      rcases le_total ((triThrough G e : ℝ) * wΔ) 1 with hc | hc
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
        ring
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
        ring
    rw [Finset.sum_congr rfl (fun e _ => hpt e), Finset.sum_add_distrib]
    have hb2 : ∑ e ∈ G.edgeFinset, (1 - (triThrough G e : ℝ) * wΔ) = 0 := by
      have h := hbal
      rw [← neg_eq_zero, ← Finset.sum_neg_distrib] at h
      rw [← h]
      exact Finset.sum_congr rfl (fun e _ => by ring)
    rw [hb2, add_zero]
  have hsumeq : ∑ e ∈ G.edgeFinset, F.f (Ghat.edge e) Ghat.snk =
      ∑ e ∈ G.edgeFinset, max (1 - (triThrough G e : ℝ) * wΔ) 0 := by
    rw [hcap]
    have hall : ∑ e ∈ G.edgeFinset, F.f (Ghat.edge e) Ghat.snk =
        ∑ e : Sym2 V, F.f (Ghat.edge e) Ghat.snk :=
      Finset.sum_subset (Finset.subset_univ _)
        (fun e _ he => sinkflow_zero_of_notMem G wΔ F he)
    rw [hall, ← value_eq_sink_sum, hF]
  intro e he
  exact (Finset.sum_eq_sum_iff_of_le (fun i _ => hle i)).mp hsumeq e he
end LeanPool.DrossFractionalTriangleDecomposition
