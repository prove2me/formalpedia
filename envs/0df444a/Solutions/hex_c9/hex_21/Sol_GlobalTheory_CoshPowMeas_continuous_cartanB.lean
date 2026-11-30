-- Prove2me | solution 1 for GlobalTheory.CoshPowMeas.continuous_cartanB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:43:21.7549+00:00
-- url     : https://prove2.me/submissions/7ab171a5-391c-434c-bd04-7f18caa02a62

import Mathlib
import Definitions.hex_cb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StarMulOfMemKc
import Definitions.hex_2d.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsContinuousOnPolarLog
import Definitions.hex_46.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurableCoshPow
import Theorems.hex_4e.hex_0f.Thm_GlobalTheory_CompactDualExists_continuous_mat
import Theorems.hex_7b.hex_a6.Thm_GlobalTheory_PolarLogCont_continuousOn_halfLog
import Theorems.hex_47.hex_be.Thm_GlobalTheory_UpqTopology_continuous_mat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoshPowMeas
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower GlobalTheory.CartanInt Matrix MeasureTheory
open Filter Topology
variable {p q : ℕ}
namespace GlobalTheory.CoshPowMeas
theorem _root_.solution : Continuous (cartanB : UpqT p q → Matrix (Fin p) (Fin q) ℂ) := by
  have h : Continuous fun g : UpqT p q => GlobalTheory.PolarLogCont.halfLog (UpqT.mat g) :=
    GlobalTheory.PolarLogCont.continuousOn_halfLog.comp_continuous GlobalTheory.UpqTopology.continuous_mat
      fun g => Units.isUnit (show Formalism.UG.Upq p q from g).1
  have hc : Continuous fun M : Mat p q => M.toBlocks₁₂ := by
    refine continuous_matrix fun i j => ?_
    exact continuous_id.matrix_elem (Sum.inl i) (Sum.inr j)
  exact hc.comp h
end GlobalTheory.CoshPowMeas
