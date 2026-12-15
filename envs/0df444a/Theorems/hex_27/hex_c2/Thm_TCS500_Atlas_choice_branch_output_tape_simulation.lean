-- Prove2me | Theorems.hex_27.hex_c2.Thm_TCS500_Atlas_choice_branch_output_tape_simulation
-- name    : TCS500.Atlas.choice_branch_output_tape_simulation
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T04:30:05.992287+00:00
-- url     : https://prove2.me/theorems/27c22250-ce6f-5eff-be62-6f32d3bdc99f
-- title:
--   Sequential simulation of a choice branch and a deterministic output consumer
-- statement:
--   Given any Atlas producer G and deterministic consumer V, one Atlas machine follows the chosen branch of G, runs V on the emitted word, and returns its Boolean answer. The required fuel is at most a fixed multiple of the sum of the two original fuel budgets plus one. The simulation is only required on pairs of halting runs.
-- source:
--   TCS500 #441 · P versus NP intersect coNP, https://prove2.me/theorems/43bf2707-49ec-5c11-8561-1846942af149 ; the specific bounded guess interface is from https://prove2.me/theorems/835e7c30-dbe2-58d0-a154-2646aa6e1a4f .

import Mathlib
import Definitions.hex_6c.hex_bf.Def_AtlasPrattFactorThreshold

open AtlasA AtlasPratt

theorem TCS500.Atlas.choice_branch_output_tape_simulation :
    ∀ G V : TM, Deterministic V → ∃ (C : TM) (a : Nat),
      ∀ (x : Bits) (ch : Nat → Bool) (t u : Nat) (r s : Result),
        G.exec x ch t (initial G) = some r →
        V.exec r.output (fun _ => false) u (initial V) = some s →
        ∃ k h, k ≤ a * (t + u + 1) ∧ C.exec x ch k (initial C) = some h ∧
          h.yes = s.yes := by sorry
