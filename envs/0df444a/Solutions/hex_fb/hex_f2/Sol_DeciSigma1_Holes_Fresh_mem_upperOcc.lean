-- Prove2me | solution 1 for DeciSigma1.Holes.Fresh.mem_upperOcc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T12:44:18.312701+00:00
-- url     : https://prove2.me/submissions/35f9cbc9-bc62-4a1e-83ae-d47ae96bba98

module
public import Definitions.hex_60.hex_2d.Def_LeanPool_DeciSigma1_Holes_Fresh_Hierarchy
public import Mathlib.Order.Nat
public import Mathlib.Algebra.GroupWithZero.Nat
public import Definitions.hex_13.hex_d9.Def_LeanPool_DeciSigma1_Holes_Fresh_Parsing
public import Theorems.hex_27.hex_f6.Thm_DeciSigma1_Automata_mem_wordsUpTo
public import Theorems.hex_8c.hex_b1.Thm_DeciSigma1_Holes_Fresh_marker_zero
public import Theorems.hex_bc.hex_ed.Thm_DeciSigma1_Holes_Fresh_mem_active_one
public import Theorems.hex_b7.hex_de.Thm_DeciSigma1_Holes_Fresh_mem_active_zero
public import Theorems.hex_df.hex_a5.Thm_DeciSigma1_runFrom_cons
public import Theorems.hex_74.hex_05.Thm_DeciSigma1_runFrom_nil
public import Theorems.hex_b9.hex_a1.Thm_DeciSigma1_runFrom_snoc
attribute [local simp] DeciSigma1.Automata.mem_wordsUpTo
attribute [local simp] DeciSigma1.Holes.Fresh.marker_zero
attribute [local simp] DeciSigma1.Holes.Fresh.mem_active_one
attribute [local simp] DeciSigma1.Holes.Fresh.mem_active_zero
attribute [local simp] DeciSigma1.runFrom_cons
attribute [local simp] DeciSigma1.runFrom_nil
attribute [local simp] DeciSigma1.runFrom_snoc



set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Holes DeciSigma1.Holes.Fresh
open Finset
variable {α : Type} [DecidableEq α] {k : ℕ}
namespace DeciSigma1.Holes.Fresh
theorem _root_.solution {W : Fin k → List α} {t : ℕ} {o : Fin k × ℕ × ℕ} :
    o ∈ upperOccurrences W t ↔ W o.1 ≠ [] ∧ o.2.2 ∈ anchors W (t + 1) o.1 ∧ o.2.1 =
        upperOccurrenceStart W t o.1 o.2.2 := by
  obtain ⟨l, s, e⟩ := o
  simp only [upperOccurrences, mem_biUnion, mem_filter, mem_univ, true_and, mem_image,
    Prod.mk.injEq]
  constructor
  · rintro ⟨l', hl', e', he', rfl, rfl, rfl⟩; exact ⟨hl', he', rfl⟩
  · rintro ⟨hl, he, rfl⟩; exact ⟨l, hl, e, he, rfl, rfl, rfl⟩
end DeciSigma1.Holes.Fresh
