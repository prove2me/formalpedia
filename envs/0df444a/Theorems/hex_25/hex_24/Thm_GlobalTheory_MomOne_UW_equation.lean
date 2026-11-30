-- Prove2me | Theorems.hex_25.hex_24.Thm_GlobalTheory_MomOne_UW_equation
-- name    : GlobalTheory.MomOne.UW.equation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:47:14.196483+00:00
-- url     : https://prove2.me/theorems/2524a0f4-77aa-497a-8803-99c80573354b
-- title:
--   UW: equation
-- statement:
--   The UW construction uses the equation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/UwEllipticFlow.lean#L52-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/UwEllipticFlow.lean#L52-L62

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_76.hex_25.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_WeierstrassPAddOfNeOfDerivNeZero
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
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

theorem GlobalTheory.MomOne.UW.equation (h : M.Ok) {z : ℂ} (hz : z ∉ M.L.lattice) :
    M.y z ^ 2 + M.ι.symm M.W.a₁ * M.x z * M.y z + M.ι.symm M.W.a₃ * M.y z =
      M.x z ^ 3 + M.ι.symm M.W.a₂ * M.x z ^ 2 + M.ι.symm M.W.a₄ * M.x z + M.ι.symm M.W.a₆ := by sorry
