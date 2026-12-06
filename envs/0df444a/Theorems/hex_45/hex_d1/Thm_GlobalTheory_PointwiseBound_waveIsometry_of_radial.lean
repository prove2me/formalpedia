-- Prove2me | Theorems.hex_45.hex_d1.Thm_GlobalTheory_PointwiseBound_waveIsometry_of_radial
-- name    : GlobalTheory.PointwiseBound.waveIsometry_of_radial
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T20:45:46.924486+00:00
-- url     : https://prove2.me/theorems/45d1e37a-9e8b-54a9-8eb3-60028289dbc6
-- title:
--   Pointwise Bound: wave Isometry of radial
-- statement:
--   The Pointwise Bound construction uses the wave Isometry of radial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WaveIsometryOfRadial.lean#L51-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WaveIsometryOfRadial.lean#L51-L56

import Mathlib
import Definitions.hex_1d.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MemLevelZeroOfMemGroup
import Definitions.hex_2d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsNormBoundThreeFamilies
import Definitions.hex_d4.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutDec
import Definitions.hex_d9.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_BesselIntegrals_BesselXiIntegrable
import Definitions.hex_47.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsometryOfBounded
import Definitions.hex_70.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PictureMemStableBounded
import Definitions.hex_f8.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PlaneWaveBoundOfCompactPositivity
import Definitions.hex_a0.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LiftBoundOfCompactPositivity
import Definitions.hex_30.hex_70.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PosAtOfCptCoefOfThmPActualCpt
import Definitions.hex_d8.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WaveIsometryOfRadial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PointwiseBound
noncomputable section
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.QuantumDeterminants

theorem GlobalTheory.PointwiseBound.waveIsometry_of_radial (hRad : JC.RadialModuleForm) : KB.VIsoCpt := by sorry
