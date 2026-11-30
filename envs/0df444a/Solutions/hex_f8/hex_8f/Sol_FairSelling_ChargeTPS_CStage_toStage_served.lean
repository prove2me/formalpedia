-- Prove2me | solution 1 for FairSelling.ChargeTPS.CStage.toStage_served
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T01:16:20.882605+00:00
-- url     : https://prove2.me/submissions/9cf8e3ff-8363-4acf-9b94-42591d528879

import Mathlib
import Definitions.hex_a9.hex_cb.Def_RequestProject_Selling
import Definitions.hex_64.hex_c0.Def_RequestProject_EpsEnvy
import Definitions.hex_16.hex_c1.Def_RequestProject_LemmaEleven
import Definitions.hex_65.hex_44.Def_RequestProject_TPSApprox
import Definitions.hex_b4.hex_8e.Def_RequestProject_TPSCompute
import Definitions.hex_f6.hex_f1.Def_RequestProject_TPSSefxGeneral
import Definitions.hex_9f.hex_50.Def_RequestProject_TPSSefxCharge

set_option autoImplicit true
open scoped BigOperators
open FairSelling
open FairSelling.ChargeTPS
variable {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ}
open FairSelling.ChargeTPS.CStage
variable (v : Fin n → G → ℝ) (p : G → ℝ) (eps : ℝ)
omit [Fintype G]
namespace FairSelling.ChargeTPS.CStage
theorem _root_.solution (s : CStage G n) : (s.toStage).served = s.served := rfl
end FairSelling.ChargeTPS.CStage
