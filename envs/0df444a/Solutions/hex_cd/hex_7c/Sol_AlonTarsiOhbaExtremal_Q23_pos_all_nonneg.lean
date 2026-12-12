-- Prove2me | solution 1 for AlonTarsiOhbaExtremal.Q23_pos_all_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:52:31.824091+00:00
-- url     : https://prove2.me/submissions/9f3f540f-40dc-4361-9c21-8737d9fb6853

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C
import Theorems.hex_0f.hex_3e.Thm_AlonTarsiOhbaExtremal_int_pow_nonneg

open AlonTarsiOhbaExtremal

theorem solution (u : Int) (hu : 0 ≤ u) : 0 < Q23 u := by
  unfold Q23
  have p1 := int_pow_nonneg u hu 1
  have p2 := int_pow_nonneg u hu 2
  have p3 := int_pow_nonneg u hu 3
  have p4 := int_pow_nonneg u hu 4
  have p5 := int_pow_nonneg u hu 5
  have p6 := int_pow_nonneg u hu 6
  have p7 := int_pow_nonneg u hu 7
  have p8 := int_pow_nonneg u hu 8
  have p9 := int_pow_nonneg u hu 9
  have p10 := int_pow_nonneg u hu 10
  have p11 := int_pow_nonneg u hu 11
  have p12 := int_pow_nonneg u hu 12
  have p13 := int_pow_nonneg u hu 13
  have p14 := int_pow_nonneg u hu 14
  omega
