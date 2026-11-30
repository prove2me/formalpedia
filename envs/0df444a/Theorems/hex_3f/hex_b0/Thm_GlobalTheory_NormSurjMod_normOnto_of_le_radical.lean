-- Prove2me | Theorems.hex_3f.hex_b0.Thm_GlobalTheory_NormSurjMod_normOnto_of_le_radical
-- name    : GlobalTheory.NormSurjMod.normOnto_of_le_radical
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:48:54.488617+00:00
-- url     : https://prove2.me/theorems/3fb0f599-bd7b-5e3c-bb74-26c76440265d
-- title:
--   Norm Surj Mod: norm Onto of le radical
-- statement:
--   The Norm Surj Mod construction uses the norm Onto of le radical property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormOntoOfLeRadical.lean#L63-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormOntoOfLeRadical.lean#L63-L76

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

theorem GlobalTheory.NormSurjMod.normOnto_of_le_radical [IsNoetherianRing R] (σ : R →+* R) (K I : Ideal R) (hKI : K ≤ I)
    (hIK : I ≤ K.radical) (h : NormOnto σ K) : NormOnto σ I := by sorry
