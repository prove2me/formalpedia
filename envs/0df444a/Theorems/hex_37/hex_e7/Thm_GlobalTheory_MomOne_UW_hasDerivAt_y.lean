-- Prove2me | Theorems.hex_37.hex_e7.Thm_GlobalTheory_MomOne_UW_hasDerivAt_y
-- name    : GlobalTheory.MomOne.UW.hasDerivAt_y
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:02:09.98785+00:00
-- url     : https://prove2.me/theorems/37e7322a-3ee6-54ac-bbd1-3937c763f800
-- title:
--   UW: has Deriv At y
-- statement:
--   The UW construction uses the has Deriv At y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/UwEllipticFlow.lean#L72-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/UwEllipticFlow.lean#L72-L82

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

theorem GlobalTheory.MomOne.UW.hasDerivAt_y (h : M.Ok) {z : ℂ} (hz : z ∉ M.L.lattice) :
    HasDerivAt M.y (M.c * (3 * M.x z ^ 2 + 2 * M.ι.symm M.W.a₂ * M.x z + M.ι.symm M.W.a₄ -
      M.ι.symm M.W.a₁ * M.y z)) z := by sorry
