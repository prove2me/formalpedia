-- Prove2me | solution 1 for ULHC.inter_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T04:38:53.833353+00:00
-- url     : https://prove2.me/submissions/3aaf451d-d391-4b3b-84af-55ececa4a2d3

import Definitions.hex_df.hex_6b.Def_ULHC_NearLemma
import Definitions.hex_99.hex_12.Def_ULHC_ChainLinks
import Theorems.hex_78.hex_a3.Thm_ULHC_shared_unique
import Theorems.hex_92.hex_29.Thm_ULHC_Adj_symm
import Theorems.hex_a9.hex_3d.Thm_ULHC_Conn_symm
import Theorems.hex_aa.hex_ee.Thm_ULHC_Edge_hi_mk
import Theorems.hex_d4.hex_06.Thm_ULHC_Edge_lo_h
import Theorems.hex_b4.hex_dc.Thm_ULHC_Edge_lo_v
import Theorems.hex_38.hex_10.Thm_ULHC_Edge_q_h
import Theorems.hex_e2.hex_d0.Thm_ULHC_Edge_q_v
import Theorems.hex_b4.hex_d4.Thm_ULHC_NoTypeIII_at
import Theorems.hex_bb.hex_4f.Thm_ULHC_PStep_symm
import Theorems.hex_10.hex_2c.Thm_ULHC_cellE_frame
import Theorems.hex_1b.hex_ea.Thm_ULHC_cell_of_side
import Theorems.hex_94.hex_53.Thm_ULHC_lat1_eq
import Theorems.hex_b2.hex_ea.Thm_ULHC_lat2_eq
attribute [local simp] ULHC.Edge.hi_mk
attribute [local simp] ULHC.Edge.lo_h
attribute [local simp] ULHC.Edge.lo_v
attribute [local simp] ULHC.Edge.q_h
attribute [local simp] ULHC.Edge.q_v



set_option autoImplicit true
open ULHC
open Finset
namespace ULHC
theorem _root_.solution {d u : Pt} (hne : d ≠ u) {x y : Edge} (hx : x ∈ cellE d) (hxu : x ∈ cellE u)
    (hy : y ∈ cellE d) (hyu : y ∈ cellE u) : x = y := by
  have hnb : ∃ t', u = nb d t' := by
    rw [cellE_frame d .t] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    have hside : ∀ t', x = sideEdge d t' → ∃ t'', u = nb d t'' := fun t' h =>
      ⟨t', (cell_of_side d (tf := t') (h ▸ hxu)).resolve_left (Ne.symm hne)⟩
    rcases hx with rfl | rfl | rfl | rfl
    · exact hside _ rfl
    · exact hside _ rfl
    · exact hside _ (lat1_eq _ _)
    · exact hside _ (lat2_eq _ _)
  obtain ⟨t', ht'⟩ := hnb
  rw [shared_unique ht' hx hxu, shared_unique ht' hy hyu]
end ULHC
