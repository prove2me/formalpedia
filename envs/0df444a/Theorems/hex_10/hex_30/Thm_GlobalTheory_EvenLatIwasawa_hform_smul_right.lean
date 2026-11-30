-- Prove2me | Theorems.hex_10.hex_30.Thm_GlobalTheory_EvenLatIwasawa_hform_smul_right
-- name    : GlobalTheory.EvenLatIwasawa.hform_smul_right
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:58:01.028531+00:00
-- url     : https://prove2.me/theorems/1030d088-351a-4823-9b1e-83d4d2f5176b
-- title:
--   Even Lat Iwasawa: hform smul right
-- statement:
--   The Even Lat Iwasawa construction uses the hform smul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenIsCompactStab.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenIsCompactStab.lean#L17-L18

import Mathlib
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_94.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenIsCompactStab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open Formalism.UG
open GlobalTheory GlobalTheory.EvenLatIwasawa
variable {A : Type} [CommRing A] {n : ℕ} {σ : A →+* A} {J : Matrix (Fin n) (Fin n) A}

theorem GlobalTheory.EvenLatIwasawa.hform_smul_right (c : A) (u v : Fin n → A) : hform σ J u (c • v) = c * hform σ J u v := by sorry
