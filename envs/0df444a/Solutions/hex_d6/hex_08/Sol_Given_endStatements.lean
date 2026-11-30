-- Prove2me | solution 1 for Given.endStatements
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T12:24:32.785422+00:00
-- url     : https://prove2.me/submissions/03170b7e-b2ba-41f2-b17b-67f0188000a8

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_b1.hex_37.Def_Given_Level
import Mathlib.Tactic
import Definitions.hex_43.hex_1a.Def_Given_End
import Theorems.hex_b0.hex_39.Thm_Given_levelProposition
import Theorems.hex_fd.hex_ad.Thm_Given_eStarZero
import Theorems.hex_67.hex_85.Thm_Given_stEveryEta
import Theorems.hex_c8.hex_55.Thm_Given_stClique
import Theorems.hex_ba.hex_83.Thm_Given_stAlgorithm
import Theorems.hex_84.hex_5d.Thm_Given_stDecides
import Theorems.hex_37.hex_39.Thm_Given_stProofNamed
import Theorems.hex_4a.hex_87.Thm_Given_threeSat_through_eStar
import Theorems.hex_88.hex_bf.Thm_Given_threeSat_by_algorithm
import Theorems.hex_25.hex_54.Thm_Enumerate_stEnumeration
import Theorems.hex_ee.hex_44.Thm_Exits_stAlgorithm
import Theorems.hex_12.hex_fb.Thm_Exits_stClique
import Theorems.hex_c5.hex_8a.Thm_Exits_stDecides
import Theorems.hex_12.hex_e7.Thm_Exits_stProofNamed
import Theorems.hex_b6.hex_5e.Thm_Exits_threeSat_by_algorithm
import Theorems.hex_44.hex_23.Thm_Exits_threeSat_through_eStar
import Theorems.hex_33.hex_b3.Thm_Groundwork_Prog_Evaluator_Correct_mono
import Theorems.hex_3f.hex_fb.Thm_Groundwork_Prog_PNet_Presents_mono
import Theorems.hex_24.hex_b0.Thm_Groundwork_Stepped_Reaches_mono
import Theorems.hex_5c.hex_d1.Thm_Groundwork_Stepped_Runs_mono
import Theorems.hex_b3.hex_da.Thm_Groundwork_TM_Frag_Within_mono
import Theorems.hex_4a.hex_62.Thm_Paper_Achievable_mono
import Theorems.hex_47.hex_12.Thm_Printed_AchievedBy_mono
import Theorems.hex_7f.hex_a0.Thm_Printed_eStarZero
import Theorems.hex_87.hex_cd.Thm_Printed_groupingLemma
import Theorems.hex_8e.hex_6d.Thm_Printed_levelProposition
import Theorems.hex_c2.hex_f5.Thm_Printed_stAlgorithm
import Theorems.hex_fc.hex_77.Thm_Printed_stAnswerEachQuery
import Theorems.hex_e3.hex_42.Thm_Printed_stClique
import Theorems.hex_c5.hex_e1.Thm_Printed_stDecides
import Theorems.hex_e6.hex_a0.Thm_Printed_stEveryEta
import Theorems.hex_c4.hex_91.Thm_Printed_stHalf
import Theorems.hex_10.hex_3f.Thm_Printed_stMono
import Theorems.hex_50.hex_86.Thm_Printed_stProofNamed
import Theorems.hex_d4.hex_b9.Thm_Printed_threeSat_by_algorithm
import Theorems.hex_0a.hex_55.Thm_Printed_threeSat_through_eStar
import Theorems.hex_86.hex_ab.Thm_QueryMachines_QueryMachine_Reaches_mono
import Theorems.hex_98.hex_b7.Thm_QueryMachines_QueryMachine_Runs_mono
import Theorems.hex_67.hex_cb.Thm_QueryMachines_QueryMachine_WithinFrom_mono
import Theorems.hex_73.hex_a2.Thm_QueryMachines_QueryMachine_Within_mono
import Theorems.hex_51.hex_85.Thm_QueryMachines_stMono
import Theorems.hex_fd.hex_05.Thm_Sat3_DecidesTM_mono
import Theorems.hex_ec.hex_f1.Thm_Sat3_InRateTM_mono
import Theorems.hex_0f.hex_20.Thm_Sat3_InTimeTM_mono


set_option autoImplicit false
section
section
open Given
open Finset Groundwork Groundwork.Prog Groundwork.Prog.Count Eight Eight.SecNetworks Eight.ViaGrouping Paper QueryMachines Printed
namespace Given
theorem _root_.solution : EndStatements where
  mono := stMono
  half := stHalf
  answerEachQuery := stAnswerEachQuery
  groupingLemma := groupingLemma
  levelProposition := levelProposition
  eStarZero := eStarZero
  everyEta := stEveryEta
  clique := stClique
  enumeration := Enumerate.stEnumeration
  proofNamed := stProofNamed
  algorithm := stAlgorithm
  decides := stDecides
  through_eStar := threeSat_through_eStar
  by_algorithm := threeSat_by_algorithm
end Given
