-- Prove2me | Theorems.hex_38.hex_59.Thm_GlobalTheory_NormSurjMod_normOnto_split
-- name    : GlobalTheory.NormSurjMod.normOnto_split
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:51:08.18456+00:00
-- url     : https://prove2.me/theorems/3859ba5a-ff95-594e-853d-9cbe814a827d
-- title:
--   Norm Surj Mod: norm Onto split
-- statement:
--   The Norm Surj Mod construction uses the norm Onto split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormOntoOfLeRadical.lean#L78-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormOntoOfLeRadical.lean#L78-L103

import Mathlib
import Definitions.hex_4d.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulInvolEqOfFixed
import Definitions.hex_4f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormOntoOfLeRadical
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.NormSurjMod
variable {R : Type} [CommRing R]

theorem GlobalTheory.NormSurjMod.normOnto_split (σ : R →+* R) (hσ : ∀ a, σ (σ a) = a) (P : Ideal R) (hP : P.IsMaximal)
    (hP' : (P.comap σ).IsMaximal) (hne : P.comap σ ≠ P) : NormOnto σ (P ⊓ P.comap σ) := by sorry
