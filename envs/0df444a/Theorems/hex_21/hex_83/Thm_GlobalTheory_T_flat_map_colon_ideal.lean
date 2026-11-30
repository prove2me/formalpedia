-- Prove2me | Theorems.hex_21.hex_83.Thm_GlobalTheory_T_flat_map_colon_ideal
-- name    : GlobalTheory.T.flat_map_colon_ideal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:21:41.42994+00:00
-- url     : https://prove2.me/theorems/21836ac7-e696-4e7b-9090-1c4e1ec0bda3
-- title:
--   T: flat map colon ideal
-- statement:
--   The T construction uses the flat map colon ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlatMapColonIdealStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlatMapColonIdealStatement.lean#L6-L7

import Mathlib
import Definitions.hex_c0.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlatMapColonIdeal
import Mathlib
import Definitions.hex_8d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlatMapColonIdealStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.flat_map_colon_ideal : ∀ {A R : Type} [CommRing A] [IsNoetherianRing A] [CommRing R] (φ : A →+* R), φ.Flat → ∀ I J : Ideal A, (I.colon J).map φ = (I.map φ).colon (J.map φ) := by sorry
