-- Prove2me | solution 2 for FairSelling.PotTPS.QStage.toStage_total
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:29:36.09649+00:00
-- url     : https://prove2.me/submissions/ed3419bb-5255-4704-8fb0-27eedbd09a10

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
