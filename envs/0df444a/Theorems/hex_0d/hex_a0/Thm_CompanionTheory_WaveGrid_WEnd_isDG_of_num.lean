-- Prove2me | Theorems.hex_0d.hex_a0.Thm_CompanionTheory_WaveGrid_WEnd_isDG_of_num
-- name    : CompanionTheory.WaveGrid.WEnd.isDG_of_num
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T00:06:15.49157+00:00
-- url     : https://prove2.me/theorems/0da0a77c-00c6-5b27-b8da-2bc79242d348
-- title:
--   WEnd: is DG of num
-- statement:
--   The WEnd construction uses the is DG of num property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/WaveInputsOfHypothesesGlobal.lean#L9-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/WaveInputsOfHypothesesGlobal.lean#L9-L35

import Definitions.hex_1f.hex_ba.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_WaveBallEstimateWeightedDualAlt
import Definitions.hex_25.hex_d7.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_PowFourLeRpowNineHalves
import Definitions.hex_14.hex_ae.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_NumericalFamilyShapeGaps
import Definitions.hex_d6.hex_70.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_WaveInputsOfHypothesesGlobal
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.WaveGrid CompanionTheory.WaveGrid.WEnd
open Formalism.FourierDecayAlt BranchingSupport

theorem CompanionTheory.WaveGrid.WEnd.isDG_of_num {k r : ℕ} {lam : Fin (2 * r + k + 1) → ℝ} {u : ℕ → ℝ} {b bv ga h : ℝ} {q0 : ℕ} {R : Rep k r}
    (hN : Num k r lam u b bv ga h q0) {ν : Fin (2 * r + k + 1) → ℤ} (hν : n1 ν ≤ q0)
    (hR : R.IsDS (PI.BesselPeriodGGP.eps48 k r) fun a => lam a + (ν a : ℝ)) :
    R.IsDG (PI.BesselPeriodGGP.eps48 k r) fun a => lam a + (ν a : ℝ) := by sorry
