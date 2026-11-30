-- Prove2me | Theorems.hex_25.hex_13.Thm_GlobalTheory_T_kvalGe_orbitGainWithoutOperator
-- name    : GlobalTheory.T.kvalGe_orbitGainWithoutOperator
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:58:51.631311+00:00
-- url     : https://prove2.me/theorems/25137da5-1d51-5db0-bf0d-24c79b17787f
-- title:
--   T: kval Ge orbit Gain Without Operator
-- statement:
--   The T construction uses the kval Ge orbit Gain Without Operator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KvalGeOrbitGainWithoutOperatorStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KvalGeOrbitGainWithoutOperatorStatement.lean#L12-L13

import Mathlib
import Definitions.hex_3d.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KvalGeOrbitGainWithoutOperator
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_e5.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementB
import Definitions.hex_92.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KvalGeOrbitGainWithoutOperatorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual addC thetaInZ sumE)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.kvalGe_orbitGainWithoutOperator : ∀ (Lc : product_zeroth_first_parts.Loc) (ep : ℂ_[Lc.l]) (be : MvPowerSeries (ZMod Lc.d) ℂ_[Lc.l]), ‖ep‖ = 1 → BeStd Lc.l Lc.d be → OrbitPlaces.OrbitThetaExpansion Lc ep (-1) be → product_zeroth_first_parts.KvalGe Lc.N0 Lc.N1 Lc.l Lc.nu Lc.Th (gainA Lc) := by sorry
