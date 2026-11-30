-- Prove2me | solution 1 for FirstPassageLinearTransport.reverseLoss_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T10:59:59.101476+00:00
-- url     : https://prove2.me/submissions/a0b18def-50ad-4c1a-8c0d-294ee527bee3

import Definitions.hex_83.hex_62.Def_FirstPassageLinearTransport_Parity
import Definitions.hex_ea.hex_e3.Def_FirstPassageLinearTransport_FirstPassage
import Theorems.hex_d9.hex_17.Thm_FirstPassageLinearTransport_mem_dyadicShell
import Theorems.hex_1e.hex_27.Thm_FirstPassageLinearTransport_oddCount_zero
import Theorems.hex_23.hex_f4.Thm_FirstPassageLinearTransport_orbit_zero
import Theorems.hex_b4.hex_93.Thm_FirstPassageLinearTransport_parityBit_zero
import Theorems.hex_69.hex_4c.Thm_FirstPassageLinearTransport_shortcut_zero
attribute [local simp] FirstPassageLinearTransport.mem_dyadicShell
attribute [local simp] FirstPassageLinearTransport.oddCount_zero
attribute [local simp] FirstPassageLinearTransport.orbit_zero
attribute [local simp] FirstPassageLinearTransport.parityBit_zero
attribute [local simp] FirstPassageLinearTransport.shortcut_zero



set_option autoImplicit true
open FirstPassageLinearTransport
namespace FirstPassageLinearTransport
theorem _root_.solution (n i : ℕ) : 0 ≤ reverseLoss n i := by
  by_cases hodd : (parityBit n i : ℕ) = 1
  · simp [reverseLoss, hodd]
  · simp [reverseLoss, hodd]
end FirstPassageLinearTransport
