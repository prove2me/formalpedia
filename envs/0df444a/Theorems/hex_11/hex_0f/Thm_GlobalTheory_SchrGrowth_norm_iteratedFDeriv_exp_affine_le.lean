-- Prove2me | Theorems.hex_11.hex_0f.Thm_GlobalTheory_SchrGrowth_norm_iteratedFDeriv_exp_affine_le
-- name    : GlobalTheory.SchrGrowth.norm_iteratedFDeriv_exp_affine_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:57:45.048438+00:00
-- url     : https://prove2.me/theorems/110f11b8-045e-5f0a-8bd3-a5f39bfe8cac
-- title:
--   Schr Growth: norm iterated FDeriv exp affine le
-- statement:
--   The Schr Growth construction uses the norm iterated FDeriv exp affine le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerTranslationSeminormBound.lean#L14-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerTranslationSeminormBound.lean#L14-L38

import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_f0.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerTranslationSeminormBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SchrGrowth
open GlobalTheory.ArchUniq
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem GlobalTheory.SchrGrowth.norm_iteratedFDeriv_exp_affine_le (ℓ : V →L[ℝ] ℂ) (c : ℂ) :
    ∀ (i : ℕ) (u : V), ‖iteratedFDeriv ℝ i (fun v => Complex.exp (ℓ v + c)) u‖ ≤
      ‖Complex.exp (ℓ u + c)‖ * ‖ℓ‖ ^ i := by sorry
