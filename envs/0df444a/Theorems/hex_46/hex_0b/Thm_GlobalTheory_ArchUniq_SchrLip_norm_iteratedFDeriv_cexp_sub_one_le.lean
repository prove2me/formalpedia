-- Prove2me | Theorems.hex_46.hex_0b.Thm_GlobalTheory_ArchUniq_SchrLip_norm_iteratedFDeriv_cexp_sub_one_le
-- name    : GlobalTheory.ArchUniq.SchrLip.norm_iteratedFDeriv_cexp_sub_one_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:22:49.592011+00:00
-- url     : https://prove2.me/theorems/460b5493-29fe-5d0d-af64-f71baa0536d0
-- title:
--   Schr Lip: norm iterated FDeriv cexp sub one le
-- statement:
--   The Schr Lip construction uses the norm iterated FDeriv cexp sub one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerSmallTranslationContinuity.lean#L87-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerSmallTranslationContinuity.lean#L87-L118

import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_20.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerSmallTranslationContinuity
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap
noncomputable section
open GlobalTheory GlobalTheory.ArchUniq GlobalTheory.ArchUniq.SchrLip
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem GlobalTheory.ArchUniq.SchrLip.norm_iteratedFDeriv_cexp_sub_one_le (L : V →L[ℝ] ℂ) (κ : ℂ) (hre : ∀ x, (L x + κ).re = 0)
    {τ A : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hA : 0 ≤ A) (hL : ‖L‖ ≤ τ * A) (hκ : ‖κ‖ ≤ τ * A)
    {m i : ℕ} (hi : i ≤ m) (y : V) :
    ‖iteratedFDeriv ℝ i (fun x => Complex.exp (L x + κ) - 1) y‖ ≤ τ * (A + 1) ^ (m + 1) * (1 + ‖y‖) := by sorry
