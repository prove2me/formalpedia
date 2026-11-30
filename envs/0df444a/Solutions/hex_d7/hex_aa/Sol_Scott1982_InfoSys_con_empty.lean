-- Prove2me | solution 1 for Scott1982.InfoSys.con_empty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:08:29.32518+00:00
-- url     : https://prove2.me/submissions/2d598b83-29e1-4579-b62e-06e9d1d884b1

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Basic
import Definitions.hex_04.hex_bf.Def_Scott1982_InfoSys

set_option autoImplicit true
open Scott1982
universe u
open Scott1982.InfoSys
variable {α : Type u} [DecidableEq α] (sys : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution : (∅ : Finset α) ∈ sys.Con :=
  sys.con_subset (sys.con_sing sys.bot) (Finset.empty_subset _)
end Scott1982.InfoSys
