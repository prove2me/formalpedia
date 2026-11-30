-- Prove2me | solution 1 for ULHC.run_sound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T05:21:00.011821+00:00
-- url     : https://prove2.me/submissions/e3a4cb62-9beb-4546-95f2-77de70cdc37b

import Definitions.hex_f7.hex_95.Def_ULHC_LinkGraph
import Definitions.hex_4d.hex_33.Def_ULHC_Algorithm
import Theorems.hex_79.hex_32.Thm_ULHC_step_deg2
import Theorems.hex_aa.hex_ee.Thm_ULHC_Edge_hi_mk
import Theorems.hex_d4.hex_06.Thm_ULHC_Edge_lo_h
import Theorems.hex_b4.hex_dc.Thm_ULHC_Edge_lo_v
import Theorems.hex_38.hex_10.Thm_ULHC_Edge_q_h
import Theorems.hex_e2.hex_d0.Thm_ULHC_Edge_q_v
import Theorems.hex_21.hex_28.Thm_ULHC_Good_step
import Theorems.hex_b4.hex_d4.Thm_ULHC_NoTypeIII_at
import Theorems.hex_23.hex_db.Thm_ULHC_cncomp_eq
attribute [local simp] ULHC.Edge.hi_mk
attribute [local simp] ULHC.Edge.lo_h
attribute [local simp] ULHC.Edge.lo_v
attribute [local simp] ULHC.Edge.q_h
attribute [local simp] ULHC.Edge.q_v



set_option autoImplicit true
open ULHC
open Finset
namespace ULHC
theorem _root_.solution {V : Finset Pt} : ∀ (k : ℕ) (G : Finset Edge), Deg2 V G → run V k G = true →
    ∃ H, Deg2 V H ∧ ncomp V H = 1 := by
  intro k
  induction k with
  | zero =>
    intro G hG h
    simp only [run, beq_iff_eq] at h
    exact ⟨G, hG, by rw [← cncomp_eq hG.1]; exact h⟩
  | succ k ih =>
    intro G hG h
    simp only [run] at h
    by_cases h1 : cncomp V G = 1
    · exact ⟨G, hG, by rw [← cncomp_eq hG.1]; exact h1⟩
    · rw [if_neg (by simpa using h1)] at h
      rcases hs : step V G with _ | G'
      · rw [hs] at h; simp at h
      · rw [hs] at h
        exact ih G' (step_deg2 hG hs) h
end ULHC
