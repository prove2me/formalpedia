-- Prove2me | solution 1 for Scott1982.InfoSys.eq_directedSup_finiteApproximants
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:18:24.574434+00:00
-- url     : https://prove2.me/submissions/754f3518-cafa-4a04-986e-c5015b7338b3

import Definitions.hex_e3.hex_9e.Def_Scott1982_Factoid36
import Definitions.hex_79.hex_54.Def_Scott1982_Factoid44
import Definitions.hex_8c.hex_03.Def_Scott1982_Factoid45
import Theorems.hex_1e.hex_98.Thm_Scott1982_InfoSys_closure_le_element
import Theorems.hex_48.hex_ec.Thm_Scott1982_InfoSys_directedSup_carrier_eq_union
import Theorems.hex_75.hex_48.Thm_Scott1982_InfoSys_directedSup_le
import Theorems.hex_0e.hex_61.Thm_Scott1982_InfoSys_mem_element_iff_mem_closure


set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution (x : sys.Element) :
    x = sys.directedSup (sys.finiteApproximants x)
      (sys.nonempty_finiteApproximants x) (sys.directed_finiteApproximants x) := by
  refine le_antisymm ?_ ?_
  · -- x ≤ directedSup: every token of x lies in some ū ⊆ x
    intro a ha
    have : a ∈ sys.approxUnion x := (sys.mem_element_iff_mem_closure x a).1 ha
    obtain ⟨u, hu, huX, ha'⟩ := this
    rw [sys.directedSup_carrier_eq_union]
    exact ⟨sys.closure u hu, ⟨u, hu, huX, rfl⟩, ha'⟩
  · -- directedSup ≤ x: each approximant is ≤ x
    apply sys.directedSup_le
    intro y hy
    obtain ⟨u, hu, huX, rfl⟩ := hy
    exact sys.closure_le_element x hu huX
end Scott1982.InfoSys
