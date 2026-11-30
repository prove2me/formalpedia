-- Prove2me | Theorems.hex_3d.hex_7e.Thm_GlobalTheory_T_different_power_unramified_iff
-- name    : GlobalTheory.T.different_power_unramified_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:22:14.6138+00:00
-- url     : https://prove2.me/theorems/3d7ecf35-4dc6-4b45-82b2-01f89b3d2814
-- title:
--   T: different power unramified iff
-- statement:
--   The T construction uses the different power unramified iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/DifferentPowerUnramifiedIffStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/DifferentPowerUnramifiedIffStatement.lean#L6-L7

import Mathlib
import Definitions.hex_17.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DifferentPowerUnramifiedIff
import Mathlib
import Definitions.hex_88.hex_79.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_SplitUnramifiedPlaces
import Definitions.hex_6c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DifferentPowerUnramifiedIffStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.different_power_unramified_iff : ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [IsDedekindDomain R] [CharZero R] [Module.Finite ℤ R] (w : GlobalTheory.IndefiniteRowSideFullHecke.SplitUnramifiedPlaces.Place p R) (P : Ideal R), P.IsMaximal → (p : R) ∈ P → (P.map w.toOw).IsMaximal → (∀ Q : Ideal R, Q.IsMaximal → Q ≠ P → Q.map w.toOw = ⊤) → (∃ a b : ℕ, 0 < b ∧ (differentIdeal ℤ R).map w.toOw ^ b = Ideal.span {(p : w.Ow) ^ a}) ∧ (w.IsUnramified ↔ (differentIdeal ℤ R).map w.toOw = ⊤) := by sorry
