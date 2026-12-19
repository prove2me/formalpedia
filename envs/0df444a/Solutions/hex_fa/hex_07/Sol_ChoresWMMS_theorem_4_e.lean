-- Prove2me | solution 1 for ChoresWMMS.theorem_4_e
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:11:49.129922+00:00
-- url     : https://prove2.me/submissions/d5c2d4d7-032c-4c64-a47f-f55b6df81fe9

import Theorems.hex_ae.hex_05.Thm_ChoresWMMS_canonical_form_transfer
import Theorems.hex_01.hex_bb.Thm_ChoresWMMS_ELB_e_lower_bound

open ChoresWMMS

theorem solution (ε : ℝ) (hε : 0 < ε) :
    ∃ (n m : ℕ) (_ : NeZero n) (I : Instance (Fin n) (Fin m)),
      I.Valid ∧ I.Normalized ∧ Antitone I.w ∧ NoAllocationBetterThan I (Real.exp 1 - ε) := by
  obtain ⟨t, K, hK, _, hV, hN⟩ := ChoresWMMS.ELB.e_lower_bound ε hε
  exact canonical_form_transfer (ChoresWMMS.ELB.inst t K) hV _ hN
