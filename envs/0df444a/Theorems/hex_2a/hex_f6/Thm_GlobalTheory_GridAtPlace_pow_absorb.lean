-- Prove2me | Theorems.hex_2a.hex_f6.Thm_GlobalTheory_GridAtPlace_pow_absorb
-- name    : GlobalTheory.GridAtPlace.pow_absorb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:37:41.673995+00:00
-- url     : https://prove2.me/theorems/2af6c1ce-ac68-50f3-8f8a-ca7d99004581
-- title:
--   Grid At Place: pow absorb
-- statement:
--   The Grid At Place construction uses the pow absorb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/GridsAtPlaceLongCutNormaliserPositive.lean#L14-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/GridsAtPlaceLongCutNormaliserPositive.lean#L14-L28

import Mathlib
import Definitions.hex_03.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Jets_SupWOfSup
import Definitions.hex_d9.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_BesselIntegrals_BesselXiIntegrable
import Definitions.hex_0a.hex_0d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Cut_BPEq
import Definitions.hex_3f.hex_22.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimENF
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_d9.hex_63.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ProdFinEqProdIcc
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGridFiveApartOnCut
import Definitions.hex_63.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WaveGridLiftGridOfLayoutNormaliserBoundStatement
import Definitions.hex_ee.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GridsAtPlaceLongCutNormaliserPositive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BpJoin Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP2 Formalism.FourierDecayAlt.P.CutBPEq Formalism.QuantumDeterminants
open GlobalTheory GlobalTheory.GridAtPlace

theorem GlobalTheory.GridAtPlace.pow_absorb (C b : ℝ) (r : ℕ) (hb : 3 ≤ b) :
    (b ^ ((6 + C) * ((2 * r + 2 : ℕ) : ℝ))) ^ 2 * (5 / 4 : ℝ) ^ (3 * (r + 1)) ≤
      (b ^ ((7 + C) * ((2 * r + 2 : ℕ) : ℝ))) ^ 2 := by sorry
