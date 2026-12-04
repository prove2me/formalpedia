-- Prove2me | Theorems.hex_47.hex_61.Thm_MinDegST_Chains_sim_spec
-- name    : MinDegST.Chains.sim_spec
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T21:43:06.392+00:00
-- url     : https://prove2.me/theorems/4761b7e9-dd46-5fcc-8b90-3a27f39ba16a
-- title:
--   Specification of the clocked, bound-checked machine-code interpreter
-- statement:
--   For a machine program $P$, a memory block, a word bound $V$ and a step budget $T$, the interpreter always terminates, leaving registers outside its scratch area and the block unchanged. It reports status 1 when $P$ halted within $T$ steps with all values bounded by $V$, with the block holding the final memory and cost linear in the steps used, and status 2 when there is no such run, with cost linear in $T$.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI), helper for Lemma 16.1

import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_fe.hex_ac.Def_MinDegST_ChainProgram

set_option autoImplicit false

namespace MinDegST.Chains

open MinDegST.RAM MinDegST.Sim Function

theorem sim_spec {R b V Vo : ℕ} {P : List Op}
    (hb : R + 16 ≤ b) (hVo : b + V * V + 2 * V + 2 ≤ Vo)
    (hlen : P.length ≤ V) (hfit : ∀ o ∈ P, o.Fits V) {T : ℕ} (hT : T ≤ Vo)
    (mem : ℕ → ℤ) (hmem : ∀ j, (mem j).natAbs ≤ V) (σ : Regs) (hB : σ R = b)
    (hV : σ (R+6) = V) (hC : σ (R+5) = T) (hm : ∀ j ≤ V, σ (b+j) = mem j) :
    Runs Vo (sim R P) σ (fun k σ' =>
      Frame R b V σ σ' ∧
      ((σ' (R+4) = 1 ∧ ∃ t ≤ T, Halts P V ⟨0, mem⟩ t ∧
          (∀ u < t, ¬ isHalt P ((stepOp P)^[u] ⟨0, mem⟩)) ∧ k ≤ (4 * P.length + 48) * (t+1) + 5 ∧
          ∀ j ≤ V, σ' (b+j) = ((stepOp P)^[t] ⟨0, mem⟩).mem j) ∨
       (σ' (R+4) = 2 ∧ (¬ ∃ t ≤ T, Halts P V ⟨0, mem⟩ t) ∧
          k ≤ (4 * P.length + 48) * (T+1) + 5))) := by sorry

end MinDegST.Chains
