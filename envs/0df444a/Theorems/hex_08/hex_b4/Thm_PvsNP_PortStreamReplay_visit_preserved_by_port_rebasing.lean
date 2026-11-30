-- Prove2me | Theorems.hex_08.hex_b4.Thm_PvsNP_PortStreamReplay_visit_preserved_by_port_rebasing
-- name    : PvsNP.PortStreamReplay.visit_preserved_by_port_rebasing
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T21:52:05.831219+00:00
-- url     : https://prove2.me/theorems/08b4a89e-9c8d-5cf9-b6d8-3f835f837871
-- title:
--   A local visit replays with independently rebased sequential ports
-- statement:
--   Suppose every port read of a visit is given the same symbol after that port position has been rebased from its old origin to a new origin. Then the visit replays with all work configurations preserved and with the rebased positions as its read events.
-- source:
--   Relative one-head replay for local window geometry and exact digest movement.

import Definitions.hex_c3.hex_7b.Def_MultiplePortTiledTrace

open PvsNP PvsNP.PortStreamReplay PvsNP.WorkBoundarySplice

theorem PvsNP.PortStreamReplay.visit_preserved_by_port_rebasing {Port Read Q Γ : Type} [DecidableEq Port]
    {M : Program Port Read Q Γ} {source target : Word Port Read}
    {mask : ℤ → Bool} {owner : Bool} {start finish : Cursor Port Q Γ}
    {reads : List (Port × ℕ)} (oldOrigin newOrigin : Port → ℕ)
    (run : Segment M source mask owner start finish reads)
    (above : ∀ p, oldOrigin p ≤ start.next p)
    (agree : ∀ e ∈ reads, source e.1 e.2 =
      target e.1 (newOrigin e.1 + (e.2 - oldOrigin e.1))) :
    let rebase (c : Cursor Port Q Γ) : Cursor Port Q Γ :=
      ⟨c.work, fun p => newOrigin p + (c.next p - oldOrigin p)⟩
    Segment M target mask owner (rebase start) (rebase finish)
      (reads.map (fun e => (e.1, newOrigin e.1 + (e.2 - oldOrigin e.1)))) := by sorry
