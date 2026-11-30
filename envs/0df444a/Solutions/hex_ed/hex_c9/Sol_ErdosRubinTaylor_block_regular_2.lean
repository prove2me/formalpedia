-- Prove2me | solution 2 for ErdosRubinTaylor.block_regular
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:19:50.748333+00:00
-- url     : https://prove2.me/submissions/89e061ea-1b4f-4b76-819c-128f1506492a

module
public import Definitions.hex_e3.hex_2f.Def_ChoosabilityLib_ERTBasic
public import Definitions.hex_6c.hex_53.Def_ChoosabilityLib_ERTGallai
public import Theorems.hex_f1.hex_72.Thm_ErdosRubinTaylor_dIn_clique
public import Theorems.hex_0a.hex_52.Thm_ErdosRubinTaylor_dIn_cycle

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open ErdosRubinTaylor
variable {V : Type*} {G : SimpleGraph V}
variable [Fintype V]
namespace ErdosRubinTaylor
theorem _root_.solution {T : Set V}
    (h : IsCliqueOn G T ∨ ∃ n, Odd n ∧ Nonempty (G.induce T ≃g cycleGraph n))
    (h2 : 2 ≤ T.ncard) {u v : V} (hu : u ∈ T) (hv : v ∈ T) : dIn G T u = dIn G T v := by
  rcases h with hK | ⟨n, hn, ⟨e⟩⟩
  · rw [dIn_clique hK hu, dIn_clique hK hv]
  · rw [dIn_cycle e hn h2 hu, dIn_cycle e hn h2 hv]
end ErdosRubinTaylor
