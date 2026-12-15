-- Prove2me | solution 1 for LangtonsAnt.farSeen_true
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:34:25.070256+00:00
-- url     : https://prove2.me/submissions/de5f5de9-694d-4075-aa1b-177794737fff

import Definitions.hex_40.hex_ea.Def_LangtonsAnt_TwoCells
import Theorems.hex_a0.hex_af.Thm_LangtonsAnt_abs_crunFast
import Theorems.hex_a8.hex_cf.Thm_LangtonsAnt_crunFast_blank_pos
import Theorems.hex_97.hex_c0.Thm_LangtonsAnt_crun_snd
import Theorems.hex_97.hex_52.Thm_LangtonsAnt_exists_of_mem_posList
import Theorems.hex_8f.hex_1e.Thm_LangtonsAnt_initC_abs
import Theorems.hex_6b.hex_44.Thm_LangtonsAnt_run_add

open LangtonsAnt in
theorem solution {j : Nat} (h : farSeen j = true) :
    ∃ i, i < P * 40 + j ∧ bpos (P * 101 + i) = bpos (P * 141 + j) := by
  unfold farSeen at h
  have hm := of_decide_eq_true h
  rw [crun_snd, abs_crunFast, initC_abs, crunFast_blank_pos] at hm
  obtain ⟨i, hi, e⟩ := exists_of_mem_posList _ _ _ hm
  rw [← run_add] at e
  exact ⟨i, hi, e⟩
