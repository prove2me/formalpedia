-- Prove2me | Theorems.hex_37.hex_2c.Thm_GlobalTheory_LevOrbit_exists_gam_of_sim
-- name    : GlobalTheory.LevOrbit.exists_gam_of_sim
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:29:17.511483+00:00
-- url     : https://prove2.me/theorems/372c0b1e-3307-5715-b7e7-49e7f3cadf61
-- title:
--   Lev Orbit: exists gam of sim
-- statement:
--   The Lev Orbit construction uses the exists gam of sim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelCoverFibreTorsorTrivialLevelChanges.lean#L46-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelCoverFibreTorsorTrivialLevelChanges.lean#L46-L52

import Mathlib
import Definitions.hex_2c.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CongModRefl
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_0f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsLevMoveOfFrOver
import Definitions.hex_00.hex_40.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LiesOverFramedOfSquareLevelMoves
import Definitions.hex_6a.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointMoveCalculusStatement
import Definitions.hex_68.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrMoveTransfer
import Definitions.hex_b2.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActLevOfLiftsOfEqOne
import Definitions.hex_79.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapsClosed
import Definitions.hex_63.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFibreSimplyTransitive
import Definitions.hex_c0.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditionalStatement
import Definitions.hex_9c.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevMoveCommLevelMapOfTrivialModStatement
import Definitions.hex_25.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelStructureChangeFramedGeometricPointUniqueStatement
import Definitions.hex_d2.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCoverFibreTorsorTrivialLevelChanges
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LevPull
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevOrbit

theorem GlobalTheory.LevOrbit.exists_gam_of_sim {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
    {Dw : Datum H} (l₂ : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H) (g : Sim Dw) :
    ∃ γ : Gam Dw l₂, ∀ a, γ (Submodule.Quotient.mk a) = Submodule.Quotient.mk (g.f l₂.M a) := by sorry
