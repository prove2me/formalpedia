-- Prove2me | solution 1 for LeanPool.K5MinorFreeChoosability.RedInv.reduce
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:20:36.490238+00:00
-- url     : https://prove2.me/submissions/bd928be1-d48f-4dd3-8c19-3e3bdf4787f2

module
public import Definitions.hex_76.hex_99.Def_LeanPool_K5MinorFreeChoosability_Planar_Embedding
public import Definitions.hex_42.hex_0d.Def_LeanPool_K5MinorFreeChoosability_Planar_MinorModel
public import Definitions.hex_f5.hex_59.Def_LeanPool_K5MinorFreeChoosability_Planar_MinorClosed
public import Theorems.hex_9f.hex_75.Thm_LeanPool_K5MinorFreeChoosability_MinorModel_SameBranch_trans
public import Theorems.hex_c9.hex_3d.Thm_LeanPool_K5MinorFreeChoosability_RedInv_step
public import Theorems.hex_a7.hex_0f.Thm_LeanPool_K5MinorFreeChoosability_RIn_symm
public import Theorems.hex_dd.hex_57.Thm_LeanPool_K5MinorFreeChoosability_RIn_trans


set_option autoImplicit true
@[expose] public section
public section
open LeanPool LeanPool.K5MinorFreeChoosability
open Equiv Equiv.Perm
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
variable (M : MinorModel G H) (inK : G.Dart → Prop)
variable {M inK}
variable [DecidableEq V]
omit [DecidableEq V]
namespace LeanPool.K5MinorFreeChoosability
namespace RedInv
theorem _root_.solution [Finite G.Dart] (hKsymm : ∀ z, inK z → inK z.symm) :
    ∀ (n : ℕ) (A : Finset G.Dart) (σ α : Perm G.Dart) (r : V → V), A.card = n →
      RedInv M inK A σ α r → ∃ A' σ' α' r', RedInv M inK A' σ' α' r' ∧
        (∀ z ∈ A', inK z) ∧ eulerDefect σ' α' ≤ eulerDefect σ α := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A σ α r hn I
  by_cases hall : ∀ z ∈ A, inK z
  · exact ⟨A, σ, α, r, I, hall, le_rfl⟩
  push Not at hall
  obtain ⟨z, hzA, hzK⟩ := hall
  obtain ⟨σ', α', r', I', hδ⟩ := I.step hzA hzK hKsymm
  have hcard : ((A.erase z).erase z.symm).card < n := by
    have hz'A : z.symm ∈ A.erase z :=
      Finset.mem_erase.2 ⟨SimpleGraph.Dart.symm_ne z, I.symm_mem z hzA⟩
    rw [Finset.card_erase_of_mem hz'A, Finset.card_erase_of_mem hzA]
    have : 0 < A.card := Finset.card_pos.2 ⟨z, hzA⟩
    omega
  obtain ⟨A'', σ'', α'', r'', I'', hK'', hδ''⟩ := ih _ hcard _ _ _ _ rfl I'
  exact ⟨A'', σ'', α'', r'', I'', hK'', hδ''.trans hδ⟩
end RedInv
end LeanPool.K5MinorFreeChoosability
