-- Prove2me | solution 1 for Scott1982.InfoSys.botElement_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:11:34.964316+00:00
-- url     : https://prove2.me/submissions/197f7cc9-b12a-4071-be56-be87fa1a3fe4

import Definitions.hex_cc.hex_3b.Def_Scott1982_Factoid32
import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Theorems.hex_67.hex_50.Thm_Scott1982_InfoSys_factoid_3_2


set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution (x : sys.Element) : sys.botElement ≤ x := by
  intro a ha
  have hsub : (↑({sys.bot} : Finset α) : Set α) ⊆ x.carrier := by
    intro b hb
    have hb' : b ∈ ({sys.bot} : Finset α) := Finset.mem_coe.1 hb
    rw [Finset.mem_singleton] at hb'
    subst hb'
    exact factoid_3_2 sys x
  exact x.closed {sys.bot} a hsub ha
end Scott1982.InfoSys
