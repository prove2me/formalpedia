-- Prove2me | Theorems.hex_13.hex_ac.Thm_Formalism_L2_Th1_GD_JL_hasSubst_block
-- name    : Formalism.L2.Th1.GD.JL.hasSubst_block
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:30:00.235872+00:00
-- url     : https://prove2.me/theorems/13acae28-db5b-5f64-aa74-525303f1d4e7
-- title:
--   JL: has Subst block
-- statement:
--   The JL construction uses the has Subst block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/JetsLin.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/JetsLin.lean#L47-L49

import Definitions.hex_83.hex_24.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementA
import Definitions.hex_e7.hex_5e.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_CurveJetsUnramifiedHolds
import Definitions.hex_ce.hex_a8.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_JetsLin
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
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.C
open Formalism.L2.Th1.G
open Formalism.G (unitBall)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open Formalism.L2.Th1.GD.JL
variable {K : Type} [Field K]

theorem Formalism.L2.Th1.GD.JL.hasSubst_block {n B : Type} [Finite n] (k : B) :
    MvPowerSeries.HasSubst (fun i : n => (MvPowerSeries.X (k, i) : MvPowerSeries (B × n) K)) := by sorry
