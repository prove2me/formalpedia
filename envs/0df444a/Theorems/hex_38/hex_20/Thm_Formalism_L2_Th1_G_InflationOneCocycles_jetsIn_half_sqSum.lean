-- Prove2me | Theorems.hex_38.hex_20.Thm_Formalism_L2_Th1_G_InflationOneCocycles_jetsIn_half_sqSum
-- name    : Formalism.L2.Th1.G.InflationOneCocycles.jetsIn_half_sqSum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:18:17.589614+00:00
-- url     : https://prove2.me/theorems/3820354a-7e42-43de-be2c-b7f0cba71c7a
-- title:
--   Inflation One Cocycles: jets In half sq Sum
-- statement:
--   The Inflation One Cocycles construction uses the jets In half sq Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/RamifiedCurveKernels/PairedSquareJets/CurveJetsUnramifiedHolds.lean#L35-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/RamifiedCurveKernels/PairedSquareJets/CurveJetsUnramifiedHolds.lean#L35-L51

import Definitions.hex_d8.hex_84.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_StatementV
import Definitions.hex_28.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalC
import Definitions.hex_e7.hex_5e.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_CurveJetsUnramifiedHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.G
open Formalism.L2.Th1.C
open Formalism.L2.Th1.A (logSer expSer wpReg)
open Formalism.G (unitBall)
open Formalism.DworkPowerSeriesWeights (JetsIntegral jetPair mfact)
open Formalism.L2.Th1.G.InflationOneCocycles

theorem Formalism.L2.Th1.G.InflationOneCocycles.jetsIn_half_sqSum {K : Type} [Field K] [CharZero K] {R : Subring K} {n : Type} [Fintype n]
    {S : K} (hS : S ∈ R) {c : n → K} (hc : ∀ i, c i ∈ R) :
    JetsIn R (MvPowerSeries.C (S / 2) * sqSum c) := by sorry
