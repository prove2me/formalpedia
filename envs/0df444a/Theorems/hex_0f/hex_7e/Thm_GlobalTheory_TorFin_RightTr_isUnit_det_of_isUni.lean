-- Prove2me | Theorems.hex_0f.hex_7e.Thm_GlobalTheory_TorFin_RightTr_isUnit_det_of_isUni
-- name    : GlobalTheory.TorFin.RightTr.isUnit_det_of_isUni
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T22:48:27.535341+00:00
-- url     : https://prove2.me/theorems/0f7e3abd-e80c-55ca-9df8-1a23b356d5ce
-- title:
--   Right Tr: is Unit det of is Uni
-- statement:
--   The Right Tr construction uses the is Unit det of is Uni property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RightTranslationIntertwinesLie.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RightTranslationIntertwinesLie.lean#L24-L27

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_4e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightTranslationIntertwinesLie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
open scoped ContDiff
open GlobalTheory GlobalTheory.TorFin GlobalTheory.TorFin.RightTr
variable {n : ℕ} {G : Type} [Group G] {J : Matrix (Fin n) (Fin n) ℂ} {s : Matrix (Fin n) (Fin n) ℂ → G}

theorem GlobalTheory.TorFin.RightTr.isUnit_det_of_isUni (hJ : IsUnit J.det) {u : Matrix (Fin n) (Fin n) ℂ} (hu : IsUni J u) : IsUnit u.det := by sorry
