-- Prove2me | solution 1 for ULHC.not_mem_of_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T02:00:56.115802+00:00
-- url     : https://prove2.me/submissions/f8a1b665-793c-4058-8b22-2d78a7b776b0

import Definitions.hex_df.hex_9a.Def_ULHC_Arcs
import Definitions.hex_6d.hex_d4.Def_ULHC_D
import Theorems.hex_aa.hex_ee.Thm_ULHC_Edge_hi_mk
import Theorems.hex_d4.hex_06.Thm_ULHC_Edge_lo_h
import Theorems.hex_b4.hex_dc.Thm_ULHC_Edge_lo_v
import Theorems.hex_38.hex_10.Thm_ULHC_Edge_q_h
import Theorems.hex_e2.hex_d0.Thm_ULHC_Edge_q_v
attribute [local simp] ULHC.Edge.hi_mk
attribute [local simp] ULHC.Edge.lo_h
attribute [local simp] ULHC.Edge.lo_v
attribute [local simp] ULHC.Edge.q_h
attribute [local simp] ULHC.Edge.q_v



set_option autoImplicit true
open ULHC
open Finset
variable {V : Finset Pt} {d : Pt → ℕ} {F H : Finset Edge}
namespace ULHC
theorem _root_.solution {G : Finset Edge} {d' : Pt → ℕ} (hG : IsFactor V d' G)
    {e : Edge} {a : Pt} (ha : a ∉ V) (h : e.p = a ∨ e.q = a) : e ∉ G := by
  intro he
  obtain ⟨h1, h2⟩ := hG.1 e he
  rcases h with h | h <;> simp_all
end ULHC
