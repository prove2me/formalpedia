-- Prove2me | Theorems.hex_33.hex_7b.Thm_GlobalTheory_UHContSmooth_isClosedEmbedding_mat
-- name    : GlobalTheory.UHContSmooth.isClosedEmbedding_mat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:12:44.655156+00:00
-- url     : https://prove2.me/theorems/337b02b0-8fd7-5d88-a3d7-6821020d9d37
-- title:
--   UHCont Smooth: is Closed Embedding mat
-- statement:
--   The UHCont Smooth construction uses the is Closed Embedding mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ContinuousRepSmoothOnUH.lean#L68-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ContinuousRepSmoothOnUH.lean#L68-L89

import Mathlib
import Definitions.hex_76.hex_3b.Def_Formalism_PeriodIntegrals_UpqRep
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_e0.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ContinuousRepSmoothOnUH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.UHContSmooth
variable {n : ℕ}

theorem GlobalTheory.UHContSmooth.isClosedEmbedding_mat {H : Matrix (Fin n) (Fin n) ℂ} (hH : H * H = 1) :
    IsClosedEmbedding (mat (H := H)) := by sorry
