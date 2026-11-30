-- Prove2me | Theorems.hex_17.hex_26.Thm_GlobalTheory_T_number_field_maps_local_ring_unique
-- name    : GlobalTheory.T.number_field_maps_local_ring_unique
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:33:37.317573+00:00
-- url     : https://prove2.me/theorems/17263e9b-bf4f-46e4-baad-269cd110e3ef
-- title:
--   T: number field maps local ring unique
-- statement:
--   The T construction uses the number field maps local ring unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NumberFieldMapsLocalRingUniqueStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NumberFieldMapsLocalRingUniqueStatement.lean#L5-L6

import Mathlib
import Definitions.hex_6f.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NumberFieldMapsLocalRingUnique
import Mathlib
import Definitions.hex_b5.hex_02.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NumberFieldMapsLocalRingUniqueStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.number_field_maps_local_ring_unique : ∀ (K : Type) [Field K] [NumberField K] (B : Type) [CommRing B] [IsLocalRing B] (Ω : Type) [Field Ω] (π : B →+* Ω) (s t : K →+* B), π.comp s = π.comp t → s = t := by sorry
