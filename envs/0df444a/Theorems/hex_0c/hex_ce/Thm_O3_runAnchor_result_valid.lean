-- Prove2me | Theorems.hex_0c.hex_ce.Thm_O3_runAnchor_result_valid
-- name    : O3.runAnchor_result_valid
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:19:08.373039+00:00
-- url     : https://prove2.me/theorems/0cce1267-14bb-4fa2-baa2-abbfdf0afdef
-- title:
--   O3: run Anchor result valid
-- statement:
--   Any successful loop result records the accepted test and exact dyadic data.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Anchor.lean#L208-L230
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Anchor.lean#L208-L230

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_15.hex_ca.Def_O3_Anchor
set_option autoImplicit true
open O3

theorem O3.runAnchor_result_valid {d : ℕ} (oracle : PairOracle d) (cfg : AnchorConfig d)
    {fuel start : ℕ} {history : OracleTrace d} {result : AnchorResult d}
    (hrun : runAnchor oracle cfg fuel start history = some result) :
    result.acceptedScale = anchorScale cfg.M₀ result.epoch ∧
    result.acceptedRadius = anchorRadius cfg.G cfg.M₀ result.epoch ∧
    result.acceptedPoint =
      anchorProbePoint cfg.q cfg.x₀ cfg.g₀ cfg.G cfg.M₀ result.epoch ∧
    oracle.value result.acceptedPoint ≤
      cfg.f₀ - cfg.G * result.acceptedRadius / 2 := by sorry
