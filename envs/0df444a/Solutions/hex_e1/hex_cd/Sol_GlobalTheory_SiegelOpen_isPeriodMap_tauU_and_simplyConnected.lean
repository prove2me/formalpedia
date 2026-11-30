-- Prove2me | solution 1 for GlobalTheory.SiegelOpen.isPeriodMap_tauU_and_simplyConnected
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:14:27.948478+00:00
-- url     : https://prove2.me/submissions/060d0610-b9dc-40b2-8fac-aab64e14d431

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_91.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelPeriodMapSimplyConnected
import Theorems.hex_aa.hex_bc.Thm_GlobalTheory_SiegelOpen_isOpen_siegel
import Theorems.hex_39.hex_f5.Thm_GlobalTheory_SiegelOpen_differentiable_tauU_apply
import Theorems.hex_e8.hex_4e.Thm_GlobalTheory_SiegelOpen_simplyConnected_siegel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SiegelOpen
open GlobalTheory
namespace GlobalTheory.SiegelOpen
theorem _root_.solution :
    ∀ g : ℕ, IsPeriodMap (siegel g) tauU ∧ SimplyConnectedSpace (siegel g) := fun g =>
  ⟨⟨isOpen_siegel g, fun i j => (differentiable_tauU_apply g i j).differentiableOn,
    fun _ hb => hb⟩, simplyConnected_siegel g⟩
end GlobalTheory.SiegelOpen
