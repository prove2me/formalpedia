-- Prove2me | Theorems.hex_3c.hex_0f.Thm_PositivityTheory_KB_ChainCochainPairing_evh_zero
-- name    : PositivityTheory.KB.ChainCochainPairing.evh_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:00:40.484299+00:00
-- url     : https://prove2.me/theorems/3c0f21cf-fd6d-4f83-94c7-74dd266cecb1
-- title:
--   Chain Cochain Pairing: evh zero
-- statement:
--   The Chain Cochain Pairing construction uses the evh zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/EvaluationSums/EvhEqSum.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/EvaluationSums/EvhEqSum.lean#L25-L26

import Definitions.hex_85.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ActLPos
import Definitions.hex_45.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_EvaluationSums_SuccAboveSuccEqCons
import Definitions.hex_27.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_EvaluationSums_EvhEqSum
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

theorem PositivityTheory.KB.ChainCochainPairing.evh_zero {m : ℕ} (z : Chn G m) : evh (fun _ : Fin (m + 1) → G => (0 : ℝ)) z = 0 := by sorry
