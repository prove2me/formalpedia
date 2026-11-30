-- Prove2me | solution 1 for DeciSigma1.Holes.Fresh.BlockDeletion.windowLength_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T13:59:07.556089+00:00
-- url     : https://prove2.me/submissions/3740eaf0-9a34-454b-b575-6883b3a9f10f

module
public import Definitions.hex_77.hex_d6.Def_LeanPool_DeciSigma1_Holes_Fresh_ChannelTransport
public import Definitions.hex_f1.hex_df.Def_LeanPool_DeciSigma1_Holes_Fresh_ChannelPreservation
public import Theorems.hex_27.hex_f6.Thm_DeciSigma1_Automata_mem_wordsUpTo
public import Theorems.hex_7f.hex_c2.Thm_DeciSigma1_Holes_Fresh_length_reversedBlocks
public import Theorems.hex_84.hex_0d.Thm_DeciSigma1_Holes_Fresh_length_upperSeq
public import Theorems.hex_8c.hex_b1.Thm_DeciSigma1_Holes_Fresh_marker_zero
public import Theorems.hex_bc.hex_ed.Thm_DeciSigma1_Holes_Fresh_mem_active_one
public import Theorems.hex_b7.hex_de.Thm_DeciSigma1_Holes_Fresh_mem_active_zero
public import Theorems.hex_40.hex_d8.Thm_DeciSigma1_Holes_Fresh_mem_markerTypes
public import Theorems.hex_57.hex_c5.Thm_DeciSigma1_Words_deletePositions_empty
public import Theorems.hex_3b.hex_35.Thm_DeciSigma1_Words_deletePositions_nil
public import Theorems.hex_b4.hex_6c.Thm_DeciSigma1_Words_greatestPreimage_empty
public import Theorems.hex_e5.hex_38.Thm_DeciSigma1_Words_retainedCount_empty
public import Theorems.hex_c1.hex_80.Thm_DeciSigma1_Words_retainedCount_greatestPreimage
public import Theorems.hex_a4.hex_0c.Thm_DeciSigma1_Words_retainedCount_zero
public import Theorems.hex_df.hex_a5.Thm_DeciSigma1_runFrom_cons
public import Theorems.hex_74.hex_05.Thm_DeciSigma1_runFrom_nil
public import Theorems.hex_b9.hex_a1.Thm_DeciSigma1_runFrom_snoc
attribute [local simp] DeciSigma1.Automata.mem_wordsUpTo
attribute [local simp] DeciSigma1.Holes.Fresh.length_reversedBlocks
attribute [local simp] DeciSigma1.Holes.Fresh.length_upperSeq
attribute [local simp] DeciSigma1.Holes.Fresh.marker_zero
attribute [local simp] DeciSigma1.Holes.Fresh.mem_active_one
attribute [local simp] DeciSigma1.Holes.Fresh.mem_active_zero
attribute [local simp] DeciSigma1.Words.deletePositions_empty
attribute [local simp] DeciSigma1.Words.deletePositions_nil
attribute [local simp] DeciSigma1.Words.greatestPreimage_empty
attribute [local simp] DeciSigma1.Words.retainedCount_empty
attribute [local simp] DeciSigma1.Words.retainedCount_greatestPreimage
attribute [local simp] DeciSigma1.Words.retainedCount_zero
attribute [local simp] DeciSigma1.runFrom_cons
attribute [local simp] DeciSigma1.runFrom_nil
attribute [local simp] DeciSigma1.runFrom_snoc



set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Holes DeciSigma1.Holes.Fresh
open DeciSigma1.Readers DeciSigma1.Words
open Finset
variable {α : Type} [DecidableEq α] {k : ℕ} {S : Type} [Fintype S]
open DeciSigma1.Holes.Fresh.BlockDeletion
variable {T : Table α S k} {W : Fin k → List α} {t : ℕ} (m : BlockDeletion T W t)
namespace DeciSigma1.Holes.Fresh.BlockDeletion
theorem _root_.solution {u : List α} {c : ℕ} (hw : 0 < windowLength W t u c) :
    ∃ r, 1 ≤ r ∧ r ≤ t ∧ ∃ g ∈ active W r, marker W r g <:+ u.take c ∧
      (marker W r g).length = windowLength W t u c := by
  have hne1 : (univ : Finset (Fin t)).Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty] at hem
    simp [windowLength, hem] at hw
  obtain ⟨r, -, hr⟩ := exists_mem_eq_sup _ hne1
    (fun r : Fin t => (lowerLevelTypes W t u c r).sup List.length)
  have hne2 : (lowerLevelTypes W t u c r).Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty] at hem
    have : windowLength W t u c = 0 := by rw [windowLength, hr, hem, sup_empty]; rfl
    omega
  obtain ⟨τ, hτ, hτl⟩ := exists_mem_eq_sup _ hne2 List.length
  obtain ⟨g, hg, hs, rfl⟩ := mem_markerTypes.mp hτ
  exact ⟨r.1 + 1, by omega, by omega, g, hg, hs, by rw [windowLength, hr, hτl]⟩
end DeciSigma1.Holes.Fresh.BlockDeletion
