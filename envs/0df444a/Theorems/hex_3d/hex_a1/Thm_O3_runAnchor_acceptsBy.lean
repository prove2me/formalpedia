-- Prove2me | Theorems.hex_3d.hex_a1.Thm_O3_runAnchor_acceptsBy
-- name    : O3.runAnchor_acceptsBy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:18:48.354919+00:00
-- url     : https://prove2.me/theorems/3da1573c-6478-56f7-827d-cd837eca6327
-- title:
--   O3: run Anchor accepts By
-- statement:
--   If a specified later probe passes, the deterministic loop succeeds no later.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Anchor.lean#L182-L205
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Anchor.lean#L182-L205

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_15.hex_ca.Def_O3_Anchor
set_option autoImplicit true
open O3

theorem O3.runAnchor_acceptsBy {d : ℕ} (oracle : PairOracle d) (cfg : AnchorConfig d)
    (start extra : ℕ) (history : OracleTrace d)
    (hpass :
      let epoch := start + extra
      let D := anchorRadius cfg.G cfg.M₀ epoch
      let y := anchorProbePoint cfg.q cfg.x₀ cfg.g₀ cfg.G cfg.M₀ epoch
      oracle.value y ≤ cfg.f₀ - cfg.G * D / 2) :
    ∃ result, runAnchor oracle cfg (extra + 1) start history = some result := by sorry
