-- Prove2me | Theorems.hex_1e.hex_06.Thm_GlobalTheory_Col_NormCoeff_normOp_smap
-- name    : GlobalTheory.Col.NormCoeff.normOp_smap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:38:03.020498+00:00
-- url     : https://prove2.me/theorems/1e06540c-f562-5a71-9734-4eb8c7185a4f
-- title:
--   Norm Coeff: norm Op smap
-- statement:
--   The Norm Coeff construction uses the norm Op smap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ColemanNormOperatorPowerSeriesCoeffAutMapComm.lean#L30-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ColemanNormOperatorPowerSeriesCoeffAutMapComm.lean#L30-L38

import Mathlib
import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
import Definitions.hex_20.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ColemanNormOperatorPowerSeriesCoeffAutMapComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Col PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.Col GlobalTheory.Col.NormCoeff
variable {R : Type} [CommRing R]

theorem GlobalTheory.Col.NormCoeff.normOp_smap (R : Type) [CommRing R] (p : ℕ) [hp : Fact p.Prime] (σ : R ≃+* R) (h : PowerSeries R) :
    normOp p (smap σ h) = smap σ (normOp p h) := by sorry
