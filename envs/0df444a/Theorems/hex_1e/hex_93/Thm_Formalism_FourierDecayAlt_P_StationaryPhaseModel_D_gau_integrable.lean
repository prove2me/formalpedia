-- Prove2me | Theorems.hex_1e.hex_93.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_D_gau_integrable
-- name    : Formalism.FourierDecayAlt.P.StationaryPhaseModel.D_gau_integrable
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T21:30:38.768051+00:00
-- url     : https://prove2.me/theorems/1e938d45-c28d-4cb5-92b9-2342e0d7d39f
-- title:
--   Stationary Phase Model: D gau integrable
-- statement:
--   The Stationary Phase Model construction uses the D gau integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StationaryPhaseModel.lean#L1432-L1453
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StationaryPhaseModel.lean#L1432-L1453

import Definitions.hex_52.hex_3f.Def_Formalism_HermitianCurvature_StatementG
import Definitions.hex_25.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GaussianHessianIntegral
import Definitions.hex_42.hex_37.Def_Lemmata_GeneralBFactSecondBisForm_Goal1
import Definitions.hex_47.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StationaryPhaseModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt.G MeasureTheory Filter Topology Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StationaryPhaseModel
noncomputable section

theorem Formalism.FourierDecayAlt.P.StationaryPhaseModel.D_gau_integrable (d : ℕ) (β : ℂ) (hβ : β ≠ 0) (δ : ℝ) (hδ : 0 < δ) :
    Integrable (D_gau d δ) (muPi β (Fin d)) := by sorry
