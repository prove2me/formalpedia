-- Prove2me | Theorems.hex_2b.hex_0a.Thm_GlobalTheory_MomOne_UW_hasDerivAt_x_of_not_mem_lattice
-- name    : GlobalTheory.MomOne.UW.hasDerivAt_x_of_not_mem_lattice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:50:56.859498+00:00
-- url     : https://prove2.me/theorems/2b0a3c01-b298-4780-b185-b2522aba8d8f
-- title:
--   UW: has Deriv At x of not mem lattice
-- statement:
--   The UW construction uses the has Deriv At x of not mem lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/UwEllipticFlow.lean#L64-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/UwEllipticFlow.lean#L64-L70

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

theorem GlobalTheory.MomOne.UW.hasDerivAt_x_of_not_mem_lattice (h : M.Ok) {z : ℂ} (hz : z ∉ M.L.lattice) :
    HasDerivAt M.x (M.c * (2 * M.y z + M.ι.symm M.W.a₁ * M.x z + M.ι.symm M.W.a₃)) z := by sorry
