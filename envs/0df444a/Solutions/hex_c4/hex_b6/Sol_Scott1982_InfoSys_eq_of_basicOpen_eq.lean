-- Prove2me | solution 1 for Scott1982.InfoSys.eq_of_basicOpen_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:26:09.374377+00:00
-- url     : https://prove2.me/submissions/9ba1d647-096d-4253-8763-0602c4fdb71f

import Definitions.hex_7a.hex_6c.Def_Scott1982_Approximable
import Definitions.hex_8c.hex_03.Def_Scott1982_Factoid45
import Definitions.hex_71.hex_f4.Def_Scott1982_Factoid46

set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
namespace Scott1982.InfoSys
theorem _root_.solution (A : InfoSys α) {x y : A.Element}
    (h : ∀ u : Finset α, x ∈ A.basicOpen u ↔ y ∈ A.basicOpen u) : x = y := by
  refine le_antisymm ?_ ?_
  · intro a ha
    have : x ∈ A.basicOpen {a} := by
      intro b hb
      have : b = a := Finset.mem_singleton.mp (Finset.mem_coe.1 hb)
      subst this
      exact ha
    exact ((h {a}).1 this) (Finset.mem_coe.2 (Finset.mem_singleton_self a))
  · intro a ha
    have : y ∈ A.basicOpen {a} := by
      intro b hb
      have : b = a := Finset.mem_singleton.mp (Finset.mem_coe.1 hb)
      subst this
      exact ha
    exact ((h {a}).2 this) (Finset.mem_coe.2 (Finset.mem_singleton_self a))
end Scott1982.InfoSys
