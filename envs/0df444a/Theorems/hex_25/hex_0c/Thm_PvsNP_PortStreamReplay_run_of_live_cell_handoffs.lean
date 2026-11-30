-- Prove2me | Theorems.hex_25.hex_0c.Thm_PvsNP_PortStreamReplay_run_of_live_cell_handoffs
-- name    : PvsNP.PortStreamReplay.run_of_live_cell_handoffs
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T22:28:24.070926+00:00
-- url     : https://prove2.me/theorems/250cd18d-99fb-5cfb-b12f-be930241aaae
-- title:
--   Multiport visit replay using cell handoffs
-- statement:
--   Take a sequence of local visits with possibly different work-cell masks and prescribed control, head, and port-counter stamps. Assume that the hybrid streams agree on all positions read by the visits. On each work cell, its first use must agree with the initial tape and each later use with the exit of the most recent visit using that cell. Then these visits give a run with the prescribed initial and terminal stamps.
-- source:
--   Original live-cell argument for variable-width work-window replay.

import Lean.Elab.Tactic.Omega
import Definitions.hex_c3.hex_7b.Def_MultiplePortTiledTrace

set_option autoImplicit false

open PvsNP PvsNP.PortStreamReplay PvsNP.WorkBoundarySplice

theorem PvsNP.PortStreamReplay.run_of_live_cell_handoffs {Port Read Q Γ : Type}
    [DecidableEq Port] (M : Program Port Read Q Γ) (horizon : ℕ)
    (scope : ℕ → ℤ → Bool) (stamp : ℕ → Stamp Port Q)
    (entry exit : ℕ → Cursor Port Q Γ) (initial : ℤ → Γ)
    (source : ℕ → Word Port Read) (target : Word Port Read)
    (entryStamp : ∀ i < horizon, (entry i).stamp = stamp i)
    (exitStamp : ∀ i < horizon, (exit i).stamp = stamp (i + 1))
    (visits : ∀ i < horizon, ∃ reads, Segment M (source i) (scope i) true (entry i) (exit i) reads)
    (agree : ∀ i < horizon, ∀ port j, (stamp i).next port ≤ j → j < (stamp (i + 1)).next port →
      source i port j = target port j)
    (first : ∀ i < horizon, ∀ p, scope i p = true →
      (∀ k < i, scope k p = false) → initial p = (entry i).work.tape p)
    (handoff : ∀ i < horizon, ∀ k < i, ∀ p, scope k p = true → scope i p = true →
      (∀ j, k < j → j < i → scope j p = false) → (exit k).work.tape p = (entry i).work.tape p) :
    ∃ finalTape : ℤ → Γ,
      Run M target ⟨⟨(stamp 0).control, (stamp 0).head, initial⟩, (stamp 0).next⟩
        ⟨⟨(stamp horizon).control, (stamp horizon).head, finalTape⟩, (stamp horizon).next⟩ := by sorry
