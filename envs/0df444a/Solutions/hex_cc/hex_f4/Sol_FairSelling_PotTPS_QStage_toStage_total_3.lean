-- Prove2me | solution 3 for FairSelling.PotTPS.QStage.toStage_total
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:05:32.661394+00:00
-- url     : https://prove2.me/submissions/1e630925-0ed6-4597-8aec-f8814c3388fc

import Mathlib
import Definitions.hex_ec.hex_4f.Def_RequestProject_TPSSefxConfig
import Definitions.hex_1b.hex_6b.Def_RequestProject_TPSSefxStep
import Definitions.hex_74.hex_05.Def_RequestProject_TPSSefxPot
import Theorems.hex_a0.hex_c3.Thm_FairSelling_ChargeTPS_CStage_toStage_total

set_option autoImplicit true
open scoped BigOperators
open FairSelling
open FairSelling.PotTPS
open ChargeTPS
variable {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ}
open FairSelling.PotTPS.QStage
variable (v : Fin n → G → ℝ) (p : G → ℝ) (eps : ℝ)
variable {v p eps}
omit [Fintype G]
theorem solution (s : QStage G n) : (s.toStage).total v p = s.total v p := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold s.toStage; try unfold total; try unfold s.total; first | rfl | ring | abel | norm_num | simp_all | grind)
