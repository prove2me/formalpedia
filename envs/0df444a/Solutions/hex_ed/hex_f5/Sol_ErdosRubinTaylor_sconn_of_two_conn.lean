-- Prove2me | solution 1 for ErdosRubinTaylor.sconn_of_two_conn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:10:29.583261+00:00
-- url     : https://prove2.me/submissions/996e44ba-9228-4812-b37c-4e5fbefaa466

module
public import Definitions.hex_e3.hex_2f.Def_ChoosabilityLib_ERTBasic
public import Definitions.hex_3a.hex_ad.Def_BrooksLib_Brooks
public import Definitions.hex_16.hex_92.Def_ChoosabilityLib_ERTChoosable
public import Theorems.hex_50.hex_33.Thm_ErdosRubinTaylor_exists_third
public import Theorems.hex_9d.hex_aa.Thm_ErdosRubinTaylor_SConn_rtg
public import Theorems.hex_dc.hex_e5.Thm_ErdosRubinTaylor_rtg_mono
public import Theorems.hex_0a.hex_e9.Thm_ErdosRubinTaylor_sconn_of_hub


set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open ErdosRubinTaylor
variable {V : Type*}
namespace ErdosRubinTaylor
theorem _root_.solution {G : SimpleGraph V} {S : Set V} (h3 : 3 ≤ S.ncard)
    (h2 : ∀ x ∈ S, SConn G (S \ {x})) : SConn G S := by
  obtain ⟨a, ha⟩ := Set.nonempty_of_ncard_ne_zero (s := S) (by omega)
  refine sconn_of_hub ha fun v hv => ?_
  obtain ⟨x, hx, hxa, hxv⟩ := exists_third h3 a v
  exact rtg_mono Set.sdiff_subset
    ((h2 x hx).rtg ⟨ha, fun h => hxa h.symm⟩ ⟨hv, fun h => hxv h.symm⟩)
end ErdosRubinTaylor
