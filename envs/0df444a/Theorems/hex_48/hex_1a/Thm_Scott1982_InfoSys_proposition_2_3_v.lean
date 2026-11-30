-- Prove2me | Theorems.hex_48.hex_1a.Thm_Scott1982_InfoSys_proposition_2_3_v
-- name    : Scott1982.InfoSys.proposition_2_3_v
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:09:14.539875+00:00
-- url     : https://prove2.me/theorems/481a7ab6-3570-485e-9cef-09bdd42c7d2e
-- title:
--   Info Sys: proposition 2 3 v
-- statement:
--   **Proposition 2.3(v).** Monotonicity: `u ⊆ u'`, `u ⊢ v`, `v' ⊆ v` ⇒ `u' ⊢ v'`.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition23.lean#L63-L71
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition23.lean#L63-L71

import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Definitions.hex_de.hex_ad.Def_Scott1982_Definition22
import Definitions.hex_c7.hex_b6.Def_Scott1982_Proposition23
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.proposition_2_3_v {u u' v v' : Finset α}
    (hu : u ∈ sys.Con) (hu' : u' ∈ sys.Con)
    (hsubu : u ⊆ u') (huv : sys.EntSet u v) (hsubv : v' ⊆ v) :
    sys.EntSet u' v' := by sorry
