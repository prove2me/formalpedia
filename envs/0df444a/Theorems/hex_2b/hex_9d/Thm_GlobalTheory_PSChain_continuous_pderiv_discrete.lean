-- Prove2me | Theorems.hex_2b.hex_9d.Thm_GlobalTheory_PSChain_continuous_pderiv_discrete
-- name    : GlobalTheory.PSChain.continuous_pderiv_discrete
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:27:48.999732+00:00
-- url     : https://prove2.me/theorems/2b9dfd1e-399d-5110-9642-14c9d86b20da
-- title:
--   PSChain: continuous pderiv discrete
-- statement:
--   The PSChain construction uses the continuous pderiv discrete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PderivSubstChainRule.lean#L14-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PderivSubstChainRule.lean#L14-L24

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_d8.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PderivSubstChainRule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries
open GlobalTheory GlobalTheory.PSChain
open scoped MvPowerSeries.WithPiTopology

theorem GlobalTheory.PSChain.continuous_pderiv_discrete {σ R : Type} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
    (i : σ) : Continuous (fun f : MvPowerSeries σ R => pderiv R i f) := by sorry
