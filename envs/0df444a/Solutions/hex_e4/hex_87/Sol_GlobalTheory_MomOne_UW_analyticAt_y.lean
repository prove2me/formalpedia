-- Prove2me | solution 1 for GlobalTheory.MomOne.UW.analyticAt_y
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:55:57.585461+00:00
-- url     : https://prove2.me/submissions/8daf6417-17fb-477c-b329-a7a44a357a8e

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_76.hex_25.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_WeierstrassPAddOfNeOfDerivNeZero
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Theorems.hex_bc.hex_a9.Thm_GlobalTheory_MomOne_UW_analyticAt_x_of_not_mem_lattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne Filter PeriodPair
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.UW
variable {q : ℕ} [Fact q.Prime] (M : Mdl q)
namespace GlobalTheory.MomOne.UW
theorem _root_.solution {z : ℂ} (hz : z ∉ M.L.lattice) : AnalyticAt ℂ M.y z := by
  have h1 := M.L.analyticOnNhd_derivWeierstrassP z hz
  have h2 := analyticAt_x_of_not_mem_lattice M hz
  show AnalyticAt ℂ (fun t => (℘'[M.L] t / M.c ^ 3 - M.ι.symm M.W.a₁ * M.x t - M.ι.symm M.W.a₃) / 2) z
  fun_prop
end GlobalTheory.MomOne.UW
