-- Prove2me | Theorems.hex_42.hex_a8.Thm_GlobalTheory_TopVec_threshold_le_cut
-- name    : GlobalTheory.TopVec.threshold_le_cut
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:16:42.786994+00:00
-- url     : https://prove2.me/theorems/42a8d5a4-c2cd-5845-8432-05f3ce62dc40
-- title:
--   Top Vec: threshold le cut
-- statement:
--   The Top Vec construction uses the threshold le cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BigCellIntegralTopDensityEqLevelZero.lean#L20-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BigCellIntegralTopDensityEqLevelZero.lean#L20-L36

import Mathlib
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_61.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimE
import Definitions.hex_d9.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_BesselIntegrals_BesselXiIntegrable
import Definitions.hex_8e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Jets_ImportsAlt
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MemLpAndTendstoIntegralInnerOfEventuallyEq
import Definitions.hex_10.hex_47.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HsInnerSelfEqNormSq
import Definitions.hex_ad.hex_51.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliWordProductDecayBoundUniform
import Definitions.hex_57.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AestronglyMeasurableTopVectorSmoothCoefficientStatement
import Definitions.hex_50.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BetaCutFTendsto
import Definitions.hex_39.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelZeroPairingCutoffLocalityStatement
import Definitions.hex_97.hex_94.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelZeroPairingEqIntegralInnerTopVectorsStatement
import Definitions.hex_6c.hex_40.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TopVectorCutoffEqAndVanishStatement
import Definitions.hex_35.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BigCellIntegralTopDensityEqLevelZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Filter Topology MeasureTheory
open GlobalTheory GlobalTheory.TopVec

theorem GlobalTheory.TopVec.threshold_le_cut (k r N : ℕ) :
    B.AB k r ≤ 3 * ((r : ℝ) + 1) ^ 4 * ((N : ℝ) * (2 * (r : ℝ) + k + 1) ^ 2 + (2 * (r : ℝ) + k + 1) ^ 3) := by sorry
