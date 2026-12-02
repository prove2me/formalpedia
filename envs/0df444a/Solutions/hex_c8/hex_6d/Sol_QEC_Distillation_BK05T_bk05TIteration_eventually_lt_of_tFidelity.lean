-- Prove2me | solution 1 for QEC.Distillation.BK05T.bk05TIteration_eventually_lt_of_tFidelity
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:23:28.599234+00:00
-- url     : https://prove2.me/submissions/71f27629-a3da-41e3-b7bf-32a9a22d7677

import Theorems.hex_99.hex_dc.Thm_QEC_Distillation_BK05T_bk05TIteration_eventually_lt
import Theorems.hex_5a.hex_3d.Thm_QEC_Distillation_BK05T_bk05TFidelityError_lt_threshold_iff
import Definitions.hex_ac.hex_7d.Def_QEC_Distillation_FiveQubitT_Postselection
import Definitions.hex_4e.hex_e4.Def_QEC_Distillation_FiveQubitT_Recurrence
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.BK05T
open Semantics Semantics.Qubit
open OneQubitMagic

theorem solution
    (rho : DensityOperator QubitSpace)
    (hfidelity : bk05TFidelityThreshold < tFidelity rho)
    (target : Real) (htarget : 0 < target) :
    ∃ rounds : Nat,
      bk05TIteration (bk05TFidelityError rho) rounds < target := by
  exact bk05TIteration_eventually_lt (bk05TFidelityError rho) target
    (bk05TFidelityError_nonneg rho)
    ((bk05TFidelityError_lt_threshold_iff rho).mpr hfidelity) htarget
