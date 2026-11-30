-- Prove2me | solution 1 for PositivityTheory.KB.ChainCochainPairing.evh_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:46:27.597461+00:00
-- url     : https://prove2.me/submissions/7bf9bf4b-0532-4196-8143-4f54d9c51ba0

import Definitions.hex_85.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ActLPos
import Definitions.hex_45.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_EvaluationSums_SuccAboveSuccEqCons
import Definitions.hex_27.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_EvaluationSums_EvhEqSum
import Theorems.hex_b5.hex_ea.Thm_PositivityTheory_KB_ChainCochainPairing_evh_eq_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.ChainCochainPairing
variable {G : Type} [Group G]
namespace PositivityTheory.KB.ChainCochainPairing
theorem _root_.solution {m : ℕ} (Φ Φ' : (Fin (m + 1) → G) → ℝ) (z : Chn G m) :
    evh (fun p => Φ p - Φ' p) z = evh Φ z - evh Φ' z := by
  simp only [evh_eq_sum, mul_sub, Finsupp.sum_sub]
end PositivityTheory.KB.ChainCochainPairing
