-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.card4_pairwise
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:24:23.135831+00:00
-- url     : https://prove2.me/submissions/f597225e-75c4-4267-bffe-4bf6e09f9135

module
public import Definitions.hex_cd.hex_05.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DrossNetwork
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Definitions.hex_4f.hex_10.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_FlowSaturation
public import Theorems.hex_39.hex_4d.Thm_Contrib_MaxFlowMinCut_mem_reachableSet
attribute [local simp] Contrib.MaxFlowMinCut.mem_reachableSet



set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution {a b c d : V} (h : ({a, b, c, d} : Finset V).card = 4) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have hb3 : ({b, c, d} : Finset V).card ≤ 3 := by
    have h1 := Finset.card_insert_le b ({c, d} : Finset V)
    have h2 := Finset.card_insert_le c ({d} : Finset V)
    simp only [Finset.card_singleton] at h1 h2
    omega
  have ha : a ∉ ({b, c, d} : Finset V) := fun hmem => by
    rw [Finset.card_insert_of_mem hmem] at h
    omega
  have hbcd : ({b, c, d} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem ha] at h
    omega
  have hb : b ∉ ({c, d} : Finset V) := fun hmem => by
    rw [Finset.card_insert_of_mem hmem] at hbcd
    have h2 := Finset.card_insert_le c ({d} : Finset V)
    simp only [Finset.card_singleton] at h2
    omega
  have hcd1 : ({c, d} : Finset V).card = 2 := by
    rw [Finset.card_insert_of_notMem hb] at hbcd
    omega
  have hc : c ≠ d := by
    intro hmem
    rw [hmem] at hcd1
    simp at hcd1
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb
  exact ⟨ha.1, ha.2.1, ha.2.2, hb.1, hb.2, hc⟩
end LeanPool.DrossFractionalTriangleDecomposition
