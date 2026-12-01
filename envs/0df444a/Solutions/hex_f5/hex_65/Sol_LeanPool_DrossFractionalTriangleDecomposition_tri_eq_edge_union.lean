-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.tri_eq_edge_union
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:25:02.178908+00:00
-- url     : https://prove2.me/submissions/f3c96b2a-46f1-4bb0-856e-8398c0a925f8

module
public import Definitions.hex_4f.hex_10.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_FlowSaturation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Definitions.hex_22.hex_be.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DoubleCount
public import Theorems.hex_39.hex_4d.Thm_Contrib_MaxFlowMinCut_mem_reachableSet
attribute [local simp] Contrib.MaxFlowMinCut.mem_reachableSet



set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj] {t : Finset V}
    {e e2 : Sym2 V} (htc : t ∈ G.cliqueFinset 3) (het : e ∈ triEdges t)
    (he2 : e2 ∈ (triEdges t).erase e) : e.toFinset ∪ e2.toFinset = t := by
  have ht3 : t.card = 3 := (SimpleGraph.mem_cliqueFinset_iff.mp htc).card_eq
  have hsube : e.toFinset ⊆ t := fun z hz =>
    (Finset.mem_sym2_iff.mp (by rw [triEdges, Finset.mem_filter] at het; exact het.1)) z
      (Sym2.mem_toFinset.mp hz)
  have hsub2 : e2.toFinset ⊆ t := fun z hz =>
    (Finset.mem_sym2_iff.mp (by
      have hmem := (Finset.mem_erase.mp he2).2
      rw [triEdges, Finset.mem_filter] at hmem
      exact hmem.1)) z
      (Sym2.mem_toFinset.mp hz)
  have hsub : e.toFinset ∪ e2.toFinset ⊆ t := Finset.union_subset hsube hsub2
  have hne : e ≠ e2 := (Finset.mem_erase.mp he2).1.symm
  have hec : e.toFinset.card = 2 := by
    induction e using Sym2.inductionOn with | _ a b =>
      rw [triEdges, Finset.mem_filter, Sym2.mk_isDiag_iff] at het
      rw [Sym2.toFinset_mk_eq]; simp [Sym2.mk_isDiag_iff.not.mp (by simpa using het.2)]
  have hpc : e2.toFinset.card = 2 := by
    induction h : e2 using Sym2.inductionOn with | _ a b =>
      have hd : a ≠ b := by
        have hmem := (Finset.mem_erase.mp he2).2
        rw [triEdges, Finset.mem_filter, h] at hmem
        simpa [Sym2.mk_isDiag_iff] using hmem.2
      simp [Sym2.toFinset_mk_eq, hd]
  have hcard3 : (e.toFinset ∪ e2.toFinset).card = 3 := by
    have hle : (e.toFinset ∪ e2.toFinset).card ≤ 3 := (Finset.card_le_card hsub).trans_eq ht3
    have hinter : (e.toFinset ∩ e2.toFinset).card ≤ 1 := by
      by_contra hh
      push Not at hh
      have heq : e.toFinset = e2.toFinset := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          have hii : e.toFinset ∩ e2.toFinset = e.toFinset :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
          rw [← hii] at hz; exact (Finset.mem_inter.mp hz).2
        · omega
      exact hne (Sym2.ext fun z => by simpa [Sym2.mem_toFinset] using Finset.ext_iff.mp heq z)
    have hun := Finset.card_union_add_card_inter e.toFinset e2.toFinset
    omega
  exact Finset.eq_of_subset_of_card_le hsub (by rw [ht3, hcard3])
end LeanPool.DrossFractionalTriangleDecomposition
