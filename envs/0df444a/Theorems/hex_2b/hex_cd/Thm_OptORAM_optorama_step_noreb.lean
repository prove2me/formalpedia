-- Prove2me | Theorems.hex_2b.hex_cd.Thm_OptORAM_optorama_step_noreb
-- name    : OptORAM.optorama_step_noreb
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-12T18:23:43.230208+00:00
-- url     : https://prove2.me/theorems/2bcd3159-f77b-5b66-a10f-2519a5a67503
-- title:
--   OptORAMa: step relation for accesses without rebuild
-- statement:
--   Assume `(N+1)^4 < ℓ^ℓ` (`ht`), `N ≤ 2^w - 1`, a horizon `T ≤ 2^w`, an adversary `B` for `P` and a simulator `Sim` of `P` that is `0`-close to `P`'s real experiment at `B` for `ipI T` requests, and a list `L` in the support of `Sim (ipI T)`. Then for every access index `c < T` that is **not** followed by a rebuild (`due (2^l0 lam) (c+1) = false`), every oracle `O` and adversary `A`, the step relation `StepI hX hC h A T L O c` holds: from every pair (world state, controller state) related by `RelI … c`, the world's `c`-th access (its event list `acc … c`) and the controller's `c`-th access (draw `νI O c`, program `progI O c`, with `P`'s traces taken from `L`) can be coupled so that afterwards the states are related by `RelI … (c+1)`, or the world has entered a failure state (whose probability the hybrid error accounts for). (Formally `WSim.StepRel`, a Def in Def_OptORAMBridge.)
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, eprint 2018/892, https://eprint.iacr.org/2018/892; intermediate object of the Lean proof of OptORAM.optorama_hard (Theorem 9.2)

import Mathlib
import Definitions.hex_76.hex_60.Def_OblivRAM
import Definitions.hex_e5.hex_1f.Def_OptORAMMachine
import Definitions.hex_da.hex_49.Def_OptORAMWorld
import Definitions.hex_50.hex_85.Def_OptORAMBridge

-- Rationale: per-access simulation step (no rebuild) of the OptORAMa security proof, cut out to keep proof files under 1 MB.

set_option autoImplicit false

namespace OptORAM

open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.WRelI
  Headline.Access Headline.Rebuild Headline.PRun Headline.HInst Headline.HBud Headline.RInst Headline.WIdeal
  Headline.PData
open Headline Headline.Pub

variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)

/-- **The access step off a rebuild (piece of `OptORAM.optorama_hard`).** In the hard regime, for
every oracle `O`, adversary `A`, horizon `T ≤ 2^w`, every `P`-simulator `Sim` that is `0`-close to
`P`'s real experiment at the derived adversary `B`, every simulated list `L` in its support and every
access `c < T` that is not followed by a rebuild (`due (c+1) = false`): the step relation `StepI`
holds, i.e. the world's access `c` is coupled with the controller's access `c` so that the relation
`RelI` at `c` is carried to `c + 1` (or the world has failed). -/
theorem optorama_step_noreb (ht : (N + 1) ^ 4 < Nat.log 2 lam ^ Nat.log 2 lam) (O : Oracle w) (A : Adversary w N)
    (hNL : N ≤ 2 ^ w - 1) {Sim : ℕ → PMF (List Trace)} (B : Adversary w (NPv N lam)) (T : ℕ) (hT : T ≤ 2 ^ w)
    (hS : Close (realExp (MPv hC h) (fPv hC h) B (ipI hX hC h T)) (idealExp Sim B (ipI hX hC h T)) 0)
    (L : List Trace) (hL : L ∈ (Sim (ipI hX hC h T)).support) (c : ℕ) (hcT : c < T)
    (hd : due (2 ^ l0 lam) (c + 1) = false) : StepI hX hC h A T L O c := by
  sorry

end OptORAM
