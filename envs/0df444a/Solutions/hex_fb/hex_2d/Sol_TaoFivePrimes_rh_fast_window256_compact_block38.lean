-- Prove2me | solution 1 for TaoFivePrimes.rh_fast_window256_compact_block38
-- status  : ACCEPTED   (prove)
-- author  : @raresbuhai
-- created : 2026-10-16T12:12:19.942268+00:00
-- url     : https://prove2.me/submissions/47c8134f-8069-429f-8838-cc483fae4242

import Definitions.hex_97.hex_63.Def_TaoFivePrimes_RHFastWindow256CompactReference
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace RHFastWindow256CompactBlock38Checks
theorem row00 : RHFastWindow256CompactReference.checked (1216+0)=true := by decide +kernel
theorem row01 : RHFastWindow256CompactReference.checked (1216+1)=true := by decide +kernel
theorem row02 : RHFastWindow256CompactReference.checked (1216+2)=true := by decide +kernel
theorem row03 : RHFastWindow256CompactReference.checked (1216+3)=true := by decide +kernel
theorem row04 : RHFastWindow256CompactReference.checked (1216+4)=true := by decide +kernel
theorem row05 : RHFastWindow256CompactReference.checked (1216+5)=true := by decide +kernel
theorem row06 : RHFastWindow256CompactReference.checked (1216+6)=true := by decide +kernel
theorem row07 : RHFastWindow256CompactReference.checked (1216+7)=true := by decide +kernel
theorem row08 : RHFastWindow256CompactReference.checked (1216+8)=true := by decide +kernel
theorem row09 : RHFastWindow256CompactReference.checked (1216+9)=true := by decide +kernel
theorem row10 : RHFastWindow256CompactReference.checked (1216+10)=true := by decide +kernel
theorem row11 : RHFastWindow256CompactReference.checked (1216+11)=true := by decide +kernel
theorem row12 : RHFastWindow256CompactReference.checked (1216+12)=true := by decide +kernel
theorem row13 : RHFastWindow256CompactReference.checked (1216+13)=true := by decide +kernel
theorem row14 : RHFastWindow256CompactReference.checked (1216+14)=true := by decide +kernel
theorem row15 : RHFastWindow256CompactReference.checked (1216+15)=true := by decide +kernel
theorem row16 : RHFastWindow256CompactReference.checked (1216+16)=true := by decide +kernel
theorem row17 : RHFastWindow256CompactReference.checked (1216+17)=true := by decide +kernel
theorem row18 : RHFastWindow256CompactReference.checked (1216+18)=true := by decide +kernel
theorem row19 : RHFastWindow256CompactReference.checked (1216+19)=true := by decide +kernel
theorem row20 : RHFastWindow256CompactReference.checked (1216+20)=true := by decide +kernel
theorem row21 : RHFastWindow256CompactReference.checked (1216+21)=true := by decide +kernel
theorem row22 : RHFastWindow256CompactReference.checked (1216+22)=true := by decide +kernel
theorem row23 : RHFastWindow256CompactReference.checked (1216+23)=true := by decide +kernel
theorem row24 : RHFastWindow256CompactReference.checked (1216+24)=true := by decide +kernel
theorem row25 : RHFastWindow256CompactReference.checked (1216+25)=true := by decide +kernel
theorem row26 : RHFastWindow256CompactReference.checked (1216+26)=true := by decide +kernel
theorem row27 : RHFastWindow256CompactReference.checked (1216+27)=true := by decide +kernel
theorem row28 : RHFastWindow256CompactReference.checked (1216+28)=true := by decide +kernel
theorem row29 : RHFastWindow256CompactReference.checked (1216+29)=true := by decide +kernel
theorem row30 : RHFastWindow256CompactReference.checked (1216+30)=true := by decide +kernel
theorem row31 : RHFastWindow256CompactReference.checked (1216+31)=true := by decide +kernel
end RHFastWindow256CompactBlock38Checks

theorem solution : RHFastWindow256CompactReference.block 1216 32=true := by
 simp only [RHFastWindow256CompactReference.block,List.range_succ,List.range_zero,
  List.all_append,List.all_cons,List.all_nil,Bool.and_true,
  RHFastWindow256CompactBlock38Checks.row00,
  RHFastWindow256CompactBlock38Checks.row01,
  RHFastWindow256CompactBlock38Checks.row02,
  RHFastWindow256CompactBlock38Checks.row03,
  RHFastWindow256CompactBlock38Checks.row04,
  RHFastWindow256CompactBlock38Checks.row05,
  RHFastWindow256CompactBlock38Checks.row06,
  RHFastWindow256CompactBlock38Checks.row07,
  RHFastWindow256CompactBlock38Checks.row08,
  RHFastWindow256CompactBlock38Checks.row09,
  RHFastWindow256CompactBlock38Checks.row10,
  RHFastWindow256CompactBlock38Checks.row11,
  RHFastWindow256CompactBlock38Checks.row12,
  RHFastWindow256CompactBlock38Checks.row13,
  RHFastWindow256CompactBlock38Checks.row14,
  RHFastWindow256CompactBlock38Checks.row15,
  RHFastWindow256CompactBlock38Checks.row16,
  RHFastWindow256CompactBlock38Checks.row17,
  RHFastWindow256CompactBlock38Checks.row18,
  RHFastWindow256CompactBlock38Checks.row19,
  RHFastWindow256CompactBlock38Checks.row20,
  RHFastWindow256CompactBlock38Checks.row21,
  RHFastWindow256CompactBlock38Checks.row22,
  RHFastWindow256CompactBlock38Checks.row23,
  RHFastWindow256CompactBlock38Checks.row24,
  RHFastWindow256CompactBlock38Checks.row25,
  RHFastWindow256CompactBlock38Checks.row26,
  RHFastWindow256CompactBlock38Checks.row27,
  RHFastWindow256CompactBlock38Checks.row28,
  RHFastWindow256CompactBlock38Checks.row29,
  RHFastWindow256CompactBlock38Checks.row30,
  RHFastWindow256CompactBlock38Checks.row31]
#print axioms solution
