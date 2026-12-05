-- Prove2me | Theorems.hex_24.hex_24.Thm_GlobalTheory_TorFin_RightTr_lineOf_mul
-- name    : GlobalTheory.TorFin.RightTr.lineOf_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:13:27.429567+00:00
-- url     : https://prove2.me/theorems/2424e170-20f1-5481-a512-8f3e60233a65
-- title:
--   Right Tr: line Of mul
-- statement:
--   The Right Tr construction uses the line Of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RightTranslationIntertwinesLie.lean#L64-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RightTranslationIntertwinesLie.lean#L64-L73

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

theorem GlobalTheory.TorFin.RightTr.lineOf_mul (hJ : IsUnit J.det) (hs : IsMulOn J s) {u : Matrix (Fin n) (Fin n) ℂ} {b : G} (hu : IsUni J u)
    (hb : ∀ v, IsUni J v → b * s v = s v * b) {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : IsSkew J Z) (t : ℝ) :
    lineOf s Z t * (s u * b) = (s u * b) * lineOf s (u⁻¹ * Z * u) t := by sorry
