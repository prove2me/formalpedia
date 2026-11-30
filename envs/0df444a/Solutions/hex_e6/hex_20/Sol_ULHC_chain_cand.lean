-- Prove2me | solution 1 for ULHC.chain_cand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T05:13:13.076665+00:00
-- url     : https://prove2.me/submissions/89f1b504-3bfd-445e-b645-493852d921d9

import Definitions.hex_99.hex_12.Def_ULHC_ChainLinks
import Definitions.hex_52.hex_c9.Def_ULHC_MinPath
import Definitions.hex_f7.hex_95.Def_ULHC_LinkGraph
import Theorems.hex_dd.hex_33.Thm_ULHC_link_cells
import Theorems.hex_24.hex_e3.Thm_ULHC_cand_of_link
import Theorems.hex_aa.hex_ee.Thm_ULHC_Edge_hi_mk
import Theorems.hex_d4.hex_06.Thm_ULHC_Edge_lo_h
import Theorems.hex_b4.hex_dc.Thm_ULHC_Edge_lo_v
import Theorems.hex_38.hex_10.Thm_ULHC_Edge_q_h
import Theorems.hex_e2.hex_d0.Thm_ULHC_Edge_q_v
import Theorems.hex_b4.hex_d4.Thm_ULHC_NoTypeIII_at
attribute [local simp] ULHC.Edge.hi_mk
attribute [local simp] ULHC.Edge.lo_h
attribute [local simp] ULHC.Edge.lo_v
attribute [local simp] ULHC.Edge.q_h
attribute [local simp] ULHC.Edge.q_v



set_option autoImplicit true
open ULHC
open Finset
variable {V : Finset Pt} {G : Finset Edge}
namespace ULHC
theorem _root_.solution : ∀ (L : List StripSpec) (b : StripSpec), 1 ≤ b.n →
    (∀ j < b.n, IsCell V (cellJ b.c b.s j)) → CRChain V G b L → ∀ c ∈ L, c ∈ cand V G
  | [], _, _, _, _, c, hc => by simp at hc
  | τ :: L, b, h1, hb, hch, c, hc => by
    obtain ⟨_, hl, hrest⟩ := hch
    obtain ⟨hτ1, hτc⟩ := link_cells hl
    rcases List.mem_cons.1 hc with rfl | hc
    · exact cand_of_link h1 hb hl
    · exact solution L τ hτ1 hτc hrest c hc
end ULHC
