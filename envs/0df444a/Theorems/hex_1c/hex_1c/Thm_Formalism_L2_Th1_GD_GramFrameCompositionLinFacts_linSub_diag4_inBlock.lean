-- Prove2me | Theorems.hex_1c.hex_1c.Thm_Formalism_L2_Th1_GD_GramFrameCompositionLinFacts_linSub_diag4_inBlock
-- name    : Formalism.L2.Th1.GD.GramFrameCompositionLinFacts.linSub_diag4_inBlock
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:07:52.834701+00:00
-- url     : https://prove2.me/theorems/1c1cd1ff-fb2e-4ff9-b46e-0a467a72965e
-- title:
--   Gram Frame Composition Lin Facts: lin Sub diag4 in Block
-- statement:
--   The Gram Frame Composition Lin Facts construction uses the lin Sub diag4 in Block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/GramFrameCompositionMvExpFact.lean#L162-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/GramFrameCompositionMvExpFact.lean#L162-L170

import Definitions.hex_83.hex_24.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementA
import Definitions.hex_fe.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalA
import Definitions.hex_43.hex_f7.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_GramFrameCompositionMvExpFact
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
open Finset
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.C
open Formalism.L2.Th1.G
open Formalism.L2.Th1.G.PairedSquareConstantCoefficients
open Formalism.G (unitBall)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open Formalism.L2.Th1.GD.GramFrameCompositionLinFacts
variable {K : Type} [Field K]

theorem Formalism.L2.Th1.GD.GramFrameCompositionLinFacts.linSub_diag4_inBlock {n ν : Type} [Finite n] [Fintype ν] (M : n → ν → K) (k : Fin 4)
    (T : MvPowerSeries n K) : linSub (diag4 M) (inBlock k T) = inBlock k (linSub M T) := by sorry
