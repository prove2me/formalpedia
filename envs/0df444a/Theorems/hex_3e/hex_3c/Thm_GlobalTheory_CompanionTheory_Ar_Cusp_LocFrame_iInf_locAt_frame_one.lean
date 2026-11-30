-- Prove2me | Theorems.hex_3e.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_iInf_locAt_frame_one
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.iInf_locAt_frame_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:05:32.500704+00:00
-- url     : https://prove2.me/theorems/3e3cf168-ddcb-5af0-9c44-e2f17a2db69d
-- title:
--   Loc Frame: i Inf loc At frame one
-- statement:
--   The Loc Frame construction uses the i Inf loc At frame one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PlaceEqOneOfNotMem.lean#L265-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PlaceEqOneOfNotMem.lean#L265-L279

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

theorem GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.iInf_locAt_frame_one : ⨅ v : FinitePlace L, locAt v (frame (1 : Matrix (Fin n) (Fin n) L)) = frame 1 := by sorry
