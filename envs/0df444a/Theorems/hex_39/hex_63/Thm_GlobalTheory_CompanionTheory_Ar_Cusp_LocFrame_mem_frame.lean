-- Prove2me | Theorems.hex_39.hex_63.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_mem_frame
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.mem_frame
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:02:16.703335+00:00
-- url     : https://prove2.me/theorems/3963cb23-4218-44cb-824f-c926fd364e86
-- title:
--   Loc Frame: mem frame
-- statement:
--   The Loc Frame construction uses the mem frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PlaceEqOneOfNotMem.lean#L189-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PlaceEqOneOfNotMem.lean#L189-L200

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

theorem GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.mem_frame {T : Matrix (Fin n) (Fin n) L} {x : Fin n → L} :
    x ∈ frame T ↔ ∃ z : Fin n → 𝓞 L, x = T *ᵥ fun i => (z i : L) := by sorry
