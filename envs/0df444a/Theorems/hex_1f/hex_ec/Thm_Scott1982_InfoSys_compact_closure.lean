-- Prove2me | Theorems.hex_1f.hex_ec.Thm_Scott1982_InfoSys_compact_closure
-- name    : Scott1982.InfoSys.compact_closure
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:18:20.018885+00:00
-- url     : https://prove2.me/theorems/1fecd3e4-da55-5463-a94f-160ce3256aab
-- title:
--   Info Sys: compact closure
-- statement:
--   Compactness of finite elements: if `ū ≤ ⊔ S` for directed nonempty `S`, then
--   `ū ≤` some member of `S`.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid45.lean#L82-L92
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid45.lean#L82-L92

import Definitions.hex_e3.hex_9e.Def_Scott1982_Factoid36
import Definitions.hex_79.hex_54.Def_Scott1982_Factoid44
import Definitions.hex_8c.hex_03.Def_Scott1982_Factoid45
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.compact_closure (S : Set sys.Element) (hne : S.Nonempty) (hdir : sys.IsDirected S)
    {u : Finset α} (hu : u ∈ sys.Con)
    (hle : sys.closure u hu ≤ sys.directedSup S hne hdir) :
    ∃ z ∈ S, sys.closure u hu ≤ z := by sorry
