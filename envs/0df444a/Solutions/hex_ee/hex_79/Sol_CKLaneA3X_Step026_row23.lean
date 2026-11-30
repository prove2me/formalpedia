-- Prove2me | solution 1 for CKLaneA3X.Step026.row23
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-09-25T00:47:57.446812+00:00
-- url     : https://prove2.me/submissions/354574e7-dffa-40b7-ae2c-357767588faa

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Theorems.hex_2b.hex_8b.Thm_CKLaneA3X_Step026_row23_of_blocks
import Theorems.hex_64.hex_42.Thm_CKLaneA3X_Step026_row23_slot0
import Theorems.hex_4b.hex_2b.Thm_CKLaneA3X_Step026_row23_slot1
import Theorems.hex_31.hex_8c.Thm_CKLaneA3X_Step026_row23_slot2
import Theorems.hex_35.hex_68.Thm_CKLaneA3X_Step026_row23_slot3
import Theorems.hex_48.hex_48.Thm_CKLaneA3X_Step026_row23_slot4
import Theorems.hex_c4.hex_08.Thm_CKLaneA3X_Step026_row23_slot5
import Theorems.hex_63.hex_39.Thm_CKLaneA3X_Step026_row23_slot6
import Theorems.hex_d3.hex_5e.Thm_CKLaneA3X_Step026_row23_slot7
import Theorems.hex_47.hex_1f.Thm_CKLaneA3X_Step026_row23_slot8
import Theorems.hex_50.hex_41.Thm_CKLaneA3X_Step026_row23_slot9
import Theorems.hex_cc.hex_6f.Thm_CKLaneA3X_Step026_row23_slot10
import Theorems.hex_93.hex_8d.Thm_CKLaneA3X_Step026_row23_slot11
import Theorems.hex_1a.hex_6c.Thm_CKLaneA3X_Step026_row23_slot12
import Theorems.hex_b0.hex_6d.Thm_CKLaneA3X_Step026_row23_slot13
import Theorems.hex_fa.hex_bd.Thm_CKLaneA3X_Step026_row23_slot14
import Theorems.hex_eb.hex_67.Thm_CKLaneA3X_Step026_row23_slot15
import Theorems.hex_e7.hex_a3.Thm_CKLaneA3X_Step026_row23_slot16
import Theorems.hex_52.hex_13.Thm_CKLaneA3X_Step026_row23_slot17
import Theorems.hex_a8.hex_ab.Thm_CKLaneA3X_Step026_row23_slot18
import Theorems.hex_7e.hex_ae.Thm_CKLaneA3X_Step026_row23_slot19
import Theorems.hex_91.hex_82.Thm_CKLaneA3X_Step026_row23_slot20
import Theorems.hex_40.hex_72.Thm_CKLaneA3X_Step026_row23_slot21
import Theorems.hex_f4.hex_a9.Thm_CKLaneA3X_Step026_row23_slot22
import Theorems.hex_9b.hex_2c.Thm_CKLaneA3X_Step026_row23_slot23
import Theorems.hex_91.hex_e2.Thm_CKLaneA3X_Step026_row23_slot24
import Theorems.hex_aa.hex_91.Thm_CKLaneA3X_Step026_row23_sigma25
import Definitions.hex_ce.hex_26.Def_A3X_numeric_core
import Definitions.hex_92.hex_5d.Def_A3X_Step026_data

set_option maxRecDepth 100000
set_option maxHeartbeats 0
open CKLaneA3X

theorem solution : (TPoly.mulT D_m.P D_inner.P 24).getD 23 [] = D_mInner.P.getD 23 [] := by
  apply CKLaneA3X.Step026.row23_of_blocks
  intro i
  fin_cases i
  · exact CKLaneA3X.Step026.row23_slot0
  · exact CKLaneA3X.Step026.row23_slot1
  · exact CKLaneA3X.Step026.row23_slot2
  · exact CKLaneA3X.Step026.row23_slot3
  · exact CKLaneA3X.Step026.row23_slot4
  · exact CKLaneA3X.Step026.row23_slot5
  · exact CKLaneA3X.Step026.row23_slot6
  · exact CKLaneA3X.Step026.row23_slot7
  · exact CKLaneA3X.Step026.row23_slot8
  · exact CKLaneA3X.Step026.row23_slot9
  · exact CKLaneA3X.Step026.row23_slot10
  · exact CKLaneA3X.Step026.row23_slot11
  · exact CKLaneA3X.Step026.row23_slot12
  · exact CKLaneA3X.Step026.row23_slot13
  · exact CKLaneA3X.Step026.row23_slot14
  · exact CKLaneA3X.Step026.row23_slot15
  · exact CKLaneA3X.Step026.row23_slot16
  · exact CKLaneA3X.Step026.row23_slot17
  · exact CKLaneA3X.Step026.row23_slot18
  · exact CKLaneA3X.Step026.row23_slot19
  · exact CKLaneA3X.Step026.row23_slot20
  · exact CKLaneA3X.Step026.row23_slot21
  · exact CKLaneA3X.Step026.row23_slot22
  · exact CKLaneA3X.Step026.row23_slot23
  · exact CKLaneA3X.Step026.row23_slot24
  · exact CKLaneA3X.Step026.row23_sigma25
