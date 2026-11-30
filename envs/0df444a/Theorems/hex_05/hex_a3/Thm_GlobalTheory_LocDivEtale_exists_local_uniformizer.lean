-- Prove2me | Theorems.hex_05.hex_a3.Thm_GlobalTheory_LocDivEtale_exists_local_uniformizer
-- name    : GlobalTheory.LocDivEtale.exists_local_uniformizer
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:17:54.449523+00:00
-- url     : https://prove2.me/theorems/05a397b2-24f4-427b-a309-6f30429d2b5a
-- title:
--   Loc Div Etale: exists local uniformizer
-- statement:
--   The Loc Div Etale construction uses the exists local uniformizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDvdMulPowEtaleNbhdZeroLocus.lean#L48-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDvdMulPowEtaleNbhdZeroLocus.lean#L48-L72

import Mathlib
import Definitions.hex_89.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayHomCompAlgebraMap
import Definitions.hex_09.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvdMulPowEtaleNbhdZeroLocus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AffineCurveNbhd
noncomputable section
open GlobalTheory GlobalTheory.LocDivEtale
open IsLocalRing

theorem GlobalTheory.LocDivEtale.exists_local_uniformizer (B : Type) [CommRing B] [IsDedekindDomain B] (m : Ideal B) [m.IsPrime]
    (hm0 : m ≠ ⊥) : ∃ π ∈ m, ∀ b ∈ m, ∃ t ∉ m, ∃ c : B, t * b = π * c := by sorry
