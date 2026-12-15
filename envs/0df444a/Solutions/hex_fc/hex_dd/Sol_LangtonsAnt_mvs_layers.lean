-- Prove2me | solution 1 for LangtonsAnt.mvs_layers
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:33:29.52324+00:00
-- url     : https://prove2.me/submissions/697da678-3a6c-4102-b996-aaa68d100933

import Definitions.hex_35.hex_f6.Def_LangtonsAnt_CheckerMany
import Theorems.hex_f4.hex_d7.Thm_LangtonsAnt_mvs_cons

open LangtonsAnt in
theorem solution (ν : Nat → Nat) : ∀ {cs : List Spec}, Stacked (layers ν cs) →
    ∀ z, mvs (layers ν cs) z = moveBy ν cs z
| [], _, _ => rfl
  | a :: cs, hst, z => by
    have hst' : Stacked (a.layer ν :: layers ν cs) := hst
    show mvs (a.layer ν :: layers ν cs) z = _
    rw [mvs_cons hst' z, solution ν hst'.2 z]
    rfl
