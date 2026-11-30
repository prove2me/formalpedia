-- Prove2me | Theorems.hex_0a.hex_d5.Thm_GlobalTheory_OrbFinAf_eventually_int_of_isCompact
-- name    : GlobalTheory.OrbFinAf.eventually_int_of_isCompact
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:08:13.764446+00:00
-- url     : https://prove2.me/theorems/0ad51188-501a-5adb-af5d-96065a863b58
-- title:
--   Orb Fin Af: eventually int of is Compact
-- statement:
--   The Orb Fin Af construction uses the eventually int of is Compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyCompactUnitaryAdelicImageIntegral.lean#L10-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyCompactUnitaryAdelicImageIntegral.lean#L10-L25

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Definitions.hex_15.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyCompactUnitaryAdelicImageIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.OrbFinAf
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbFinAf

theorem GlobalTheory.OrbFinAf.eventually_int_of_isCompact {p : ℕ} (K : Set (AfP p)) (hK : IsCompact K) :
    ∀ᶠ v in (Filter.cofinite : Filter (AwayP p)), ∀ a ∈ K, AfP.eval v a ∈ v.1.adicCompletionIntegers ℚ := by sorry
