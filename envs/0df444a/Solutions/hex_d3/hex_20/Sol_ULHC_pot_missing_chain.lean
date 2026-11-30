-- Prove2me | solution 1 for ULHC.pot_missing_chain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T04:27:44.399596+00:00
-- url     : https://prove2.me/submissions/5c0466f6-318c-4055-ab89-752a9b92caed

import Definitions.hex_5e.hex_0f.Def_ULHC_V2
import Definitions.hex_da.hex_e4.Def_ULHC_Chain
import Theorems.hex_64.hex_a6.Thm_ULHC_pot_around_missing
import Theorems.hex_4f.hex_f6.Thm_ULHC_Conn_refl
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
open Finset Classical
variable {V : Finset Pt} {E : Finset Edge} {w : Edge → ℤ}
  (hS : Supp E w) (hb : Balanced w) (hE : ∀ e ∈ E, e.p ∈ V ∧ e.q ∈ V)
include hS hb hE
namespace ULHC
theorem _root_.solution {a b : Pt} (h : Relation.ReflTransGen (MissAdj V) a b) :
    pot E w a = pot E w b := by
  induction h with
  | refl => rfl
  | @tail b' c' _ hbc ih =>
    obtain ⟨hb', hc', h1, h2⟩ := hbc
    let m : Pt := (max b'.1 c'.1 - 1, max b'.2 c'.2 - 1)
    have mb : Around b' m := by
      constructor <;> simp only [m] <;> rw [abs_le] at * <;> omega
    have mc : Around c' m := by
      constructor <;> simp only [m] <;> rw [abs_le] at * <;> omega
    rw [ih, ← pot_around_missing hS hb hE hb' mb, pot_around_missing hS hb hE hc' mc]
end ULHC
