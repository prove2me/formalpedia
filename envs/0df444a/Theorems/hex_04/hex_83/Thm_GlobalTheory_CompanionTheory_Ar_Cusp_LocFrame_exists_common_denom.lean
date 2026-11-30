-- Prove2me | Theorems.hex_04.hex_83.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_exists_common_denom
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.exists_common_denom
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:02:25.118306+00:00
-- url     : https://prove2.me/theorems/048346eb-5b01-4cd9-945a-c0af36b73a8e
-- title:
--   Loc Frame: exists common denom
-- statement:
--   The Loc Frame construction uses the exists common denom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PlaceEqOneOfNotMem.lean#L202-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PlaceEqOneOfNotMem.lean#L202-L212

import Mathlib
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_b2.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_SemilocalProjection_HidaSetting
import Definitions.hex_8c.hex_b9.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ExistsIntSmulIsAdicIntegralInTensorBasis
import Definitions.hex_07.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlaceEqOneOfNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix IsDedekindDomain
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
variable {L : Type} [Field L] [NumberField L]
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.exists_common_denom (v : FinitePlace L) {y : Fin n → L} (hy : ∀ i, v (y i) ≤ 1) :
    ∃ (t : 𝓞 L) (z : Fin n → 𝓞 L), t ∉ v.maximalIdeal.asIdeal ∧ ∀ i, (t : L) * y i = z i := by sorry
