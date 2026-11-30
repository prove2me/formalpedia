-- Prove2me | solution 1 for FourierJacobi.Algebra.region_term_cleared
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T10:08:48.54102+00:00
-- url     : https://prove2.me/submissions/bdcba876-d087-46ae-a905-bab9a6691d0e

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Definitions.hex_ee.hex_35.Def_FourierJacobi_Algebra_RegionSum
import Theorems.hex_c2.hex_66.Thm_FourierJacobi_Algebra_regionCleared0
import Theorems.hex_44.hex_e5.Thm_FourierJacobi_Algebra_regionCleared1
import Theorems.hex_34.hex_6b.Thm_FourierJacobi_Algebra_regionCleared2
import Theorems.hex_9a.hex_4c.Thm_FourierJacobi_Algebra_regionCleared3
import Theorems.hex_8a.hex_53.Thm_FourierJacobi_Algebra_regionCleared4
import Theorems.hex_9c.hex_b1.Thm_FourierJacobi_Algebra_regionCleared5
import Theorems.hex_27.hex_d9.Thm_FourierJacobi_Algebra_regionCleared6
import Theorems.hex_4d.hex_cc.Thm_FourierJacobi_Algebra_regionCleared7
import Theorems.hex_27.hex_24.Thm_FourierJacobi_Algebra_regionCleared8
import Theorems.hex_de.hex_dd.Thm_FourierJacobi_Algebra_regionCleared9
import Theorems.hex_8c.hex_38.Thm_FourierJacobi_Algebra_regionCleared10
import Theorems.hex_65.hex_3c.Thm_FourierJacobi_Algebra_regionCleared11
import Theorems.hex_aa.hex_5f.Thm_FourierJacobi_Algebra_regionCleared12
import Theorems.hex_5a.hex_45.Thm_FourierJacobi_Algebra_regionCleared13
import Theorems.hex_82.hex_de.Thm_FourierJacobi_Algebra_regionCleared14
import Theorems.hex_ab.hex_1e.Thm_FourierJacobi_Algebra_regionCleared15
import Theorems.hex_08.hex_4e.Thm_FourierJacobi_Algebra_regionCleared16
import Theorems.hex_cd.hex_81.Thm_FourierJacobi_Algebra_regionCleared17
import Theorems.hex_8d.hex_ac.Thm_FourierJacobi_Algebra_regionCleared18
import Theorems.hex_36.hex_d1.Thm_FourierJacobi_Algebra_regionCleared19
import Theorems.hex_04.hex_83.Thm_FourierJacobi_Algebra_regionCleared20
import Theorems.hex_56.hex_e3.Thm_FourierJacobi_Algebra_regionCleared21
import Theorems.hex_69.hex_59.Thm_FourierJacobi_Algebra_regionCleared22
import Theorems.hex_ec.hex_bd.Thm_FourierJacobi_Algebra_regionCleared23
import Theorems.hex_42.hex_5c.Thm_FourierJacobi_Algebra_regionCleared24
import Theorems.hex_fd.hex_d4.Thm_FourierJacobi_Algebra_regionCleared25
import Theorems.hex_61.hex_96.Thm_FourierJacobi_Algebra_regionCleared26
import Theorems.hex_7c.hex_88.Thm_FourierJacobi_Algebra_regionCleared27
import Theorems.hex_f5.hex_93.Thm_FourierJacobi_Algebra_regionCleared28
import Theorems.hex_cb.hex_f2.Thm_FourierJacobi_Algebra_regionCleared29
import Theorems.hex_b0.hex_1b.Thm_FourierJacobi_Algebra_regionCleared30
import Theorems.hex_f4.hex_8d.Thm_FourierJacobi_Algebra_regionCleared31
import Theorems.hex_e9.hex_06.Thm_FourierJacobi_Algebra_regionCleared32
import Theorems.hex_ba.hex_9f.Thm_FourierJacobi_Algebra_regionCleared33
import Theorems.hex_c2.hex_50.Thm_FourierJacobi_Algebra_regionCleared34
import Theorems.hex_c3.hex_f5.Thm_FourierJacobi_Algebra_regionCleared35
import Theorems.hex_9d.hex_8c.Thm_FourierJacobi_Algebra_regionCleared36
import Theorems.hex_8e.hex_2b.Thm_FourierJacobi_Algebra_regionCleared37
import Theorems.hex_35.hex_ae.Thm_FourierJacobi_Algebra_regionCleared38
import Theorems.hex_10.hex_76.Thm_FourierJacobi_Algebra_regionCleared39
import Theorems.hex_08.hex_23.Thm_FourierJacobi_Algebra_regionCleared40
import Theorems.hex_55.hex_38.Thm_FourierJacobi_Algebra_regionCleared41
import Theorems.hex_eb.hex_31.Thm_FourierJacobi_Algebra_regionCleared42
import Theorems.hex_62.hex_cc.Thm_FourierJacobi_Algebra_regionCleared43
import Theorems.hex_64.hex_9f.Thm_FourierJacobi_Algebra_regionCleared44
import Theorems.hex_49.hex_a8.Thm_FourierJacobi_Algebra_regionCleared45
import Theorems.hex_41.hex_3d.Thm_FourierJacobi_Algebra_regionCleared46
import Theorems.hex_a7.hex_a9.Thm_FourierJacobi_Algebra_regionCleared47
import Theorems.hex_1b.hex_f0.Thm_FourierJacobi_Algebra_regionCleared48
import Theorems.hex_b6.hex_5c.Thm_FourierJacobi_Algebra_regionCleared49

set_option autoImplicit false
open FourierJacobi
open FourierJacobi.Algebra
variable {K : Type*} [Field K]
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 4000000
namespace FourierJacobi.Algebra
theorem _root_.solution (t d U V P N E F G : K)
    (hd : d ≠ 0) (hP : P ≠ 0) (hN : N ≠ 0) (hE : E ≠ 0)
    (hF : F ≠ 0) (hG : G ≠ 0) (i : Fin 50) :
    (d ^ 2 * P * N * E * F * G) * rawRegionTerms t d U V P N E F G i =
      rawRegionNumerators t d U V P N E F G i := by
  fin_cases i
  · exact regionCleared0 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared1 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared2 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared3 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared4 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared5 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared6 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared7 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared8 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared9 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared10 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared11 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared12 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared13 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared14 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared15 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared16 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared17 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared18 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared19 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared20 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared21 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared22 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared23 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared24 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared25 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared26 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared27 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared28 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared29 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared30 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared31 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared32 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared33 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared34 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared35 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared36 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared37 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared38 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared39 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared40 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared41 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared42 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared43 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared44 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared45 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared46 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared47 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared48 t d U V P N E F G hd hP hN hE hF hG
  · exact regionCleared49 t d U V P N E F G hd hP hN hE hF hG
end FourierJacobi.Algebra
