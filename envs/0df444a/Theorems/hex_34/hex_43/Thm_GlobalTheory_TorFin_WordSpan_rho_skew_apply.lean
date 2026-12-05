-- Prove2me | Theorems.hex_34.hex_43.Thm_GlobalTheory_TorFin_WordSpan_rho_skew_apply
-- name    : GlobalTheory.TorFin.WordSpan.rho_skew_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:16:35.383898+00:00
-- url     : https://prove2.me/theorems/34436575-4dcc-58c4-9f79-6516fc9ceab6
-- title:
--   Word Span: rho skew apply
-- statement:
--   The Word Span construction uses the rho skew apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EnvelopingAlgebraLineWords.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EnvelopingAlgebraLineWords.lean#L21-L28

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_4f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvelopingAlgebraLineWords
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
open GlobalTheory GlobalTheory.TorFin GlobalTheory.TorFin.WordSpan
variable {n : ℕ} {G : Type} [Group G]

theorem GlobalTheory.TorFin.WordSpan.rho_skew_apply {J : Matrix (Fin n) (Fin n) ℂ} {s : Matrix (Fin n) (Fin n) ℂ → G}
    (hs : IsMulOn J s) {ρ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.End ℂ (smLoc J s)}
    (hρ : IsRightDer J s ρ) {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : IsSkew J Z) (f : smLoc J s) :
    (ρ Z f).1 = rder (lineOf s Z) f.1 := by sorry
