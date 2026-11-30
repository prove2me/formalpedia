-- Prove2me | solution 1 for GraphBlocks.sconn_union
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:50:50.919027+00:00
-- url     : https://prove2.me/submissions/1342d93f-c453-4129-b560-8835840e6d0d

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Theorems.hex_9d.hex_aa.Thm_ErdosRubinTaylor_SConn_rtg
public import Theorems.hex_dc.hex_e5.Thm_ErdosRubinTaylor_rtg_mono
public import Theorems.hex_0a.hex_e9.Thm_ErdosRubinTaylor_sconn_of_hub


set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
open ErdosRubinTaylor
variable {G}
namespace GraphBlocks
theorem _root_.solution {S T : Set V} (hS : SConn G S) (hT : SConn G T) (h : (S ∩ T).Nonempty) :
    SConn G (S ∪ T) := by
  obtain ⟨z, hzS, hzT⟩ := h
  refine sconn_of_hub (Or.inl hzS) fun v hv => ?_
  rcases hv with hv | hv
  · exact rtg_mono Set.subset_union_left (hS.rtg hzS hv)
  · exact rtg_mono Set.subset_union_right (hT.rtg hzT hv)
end GraphBlocks
