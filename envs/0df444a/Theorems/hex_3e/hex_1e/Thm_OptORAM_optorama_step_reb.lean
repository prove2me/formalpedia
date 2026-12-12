-- Prove2me | Theorems.hex_3e.hex_1e.Thm_OptORAM_optorama_step_reb
-- name    : OptORAM.optorama_step_reb
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-12T18:23:58.63371+00:00
-- url     : https://prove2.me/theorems/3e1eb99c-669b-56aa-819a-9870ef121679
-- title:
--   OptORAMa: step relation for rebuild accesses
-- statement:
--   # Readback: `OptORAM.optorama_step_reb` Imports: Def_OblivRAM, Def_OptORAMMachine, Def_OptORAMWorld, Def_OptORAMBridge. Same hypotheses and conclusion as `optorama_step_noreb`, for the access indices `c < T` that **are** followed by a rebuild (`due (2^l0 lam) (c+1) = true`): `StepI hX hC h A T L O c`. Proof structure (in the Sol): the instance facts (layout, costs, sources, guards) are proved there and fed to `optorama_reb_generic`; the merge-coupling hypothesis of the latter is supplied by `optorama_reb_merge`.
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, eprint 2018/892, https://eprint.iacr.org/2018/892; intermediate object of the Lean proof of OptORAM.optorama_hard (Theorem 9.2)

import Mathlib
import Definitions.hex_76.hex_60.Def_OblivRAM
import Definitions.hex_e5.hex_1f.Def_OptORAMMachine
import Definitions.hex_da.hex_49.Def_OptORAMWorld
import Definitions.hex_50.hex_85.Def_OptORAMBridge

-- Rationale: per-access simulation step (with rebuild) of the OptORAMa security proof, cut out to keep proof files under 1 MB.

set_option autoImplicit false

namespace OptORAM

open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.WRelI
  Headline.Access Headline.Rebuild Headline.PRun Headline.HInst Headline.HBud Headline.RInst Headline.WIdeal
  Headline.PData
open Headline Headline.Pub

variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)

/-- **The access step at a rebuild (piece of `OptORAM.optorama_hard`).** Same as
`optorama_step_noreb`, for the accesses `c < T` that are followed by a rebuild (`due (c+1) = true`):
`StepI … c` holds. -/
theorem optorama_step_reb (ht : (N + 1) ^ 4 < Nat.log 2 lam ^ Nat.log 2 lam) (O : Oracle w) (A : Adversary w N)
    (hNL : N ≤ 2 ^ w - 1) {Sim : ℕ → PMF (List Trace)} (B : Adversary w (NPv N lam)) (T : ℕ) (hT : T ≤ 2 ^ w)
    (hS : Close (realExp (MPv hC h) (fPv hC h) B (ipI hX hC h T)) (idealExp Sim B (ipI hX hC h T)) 0)
    (L : List Trace) (hL : L ∈ (Sim (ipI hX hC h T)).support) (c : ℕ) (hcT : c < T)
    (hd : due (2 ^ l0 lam) (c + 1) = true) : StepI hX hC h A T L O c := by
  sorry

end OptORAM
