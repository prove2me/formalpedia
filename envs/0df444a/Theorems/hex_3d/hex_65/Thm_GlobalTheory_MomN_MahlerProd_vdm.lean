-- Prove2me | Theorems.hex_3d.hex_65.Thm_GlobalTheory_MomN_MahlerProd_vdm
-- name    : GlobalTheory.MomN.MahlerProd.vdm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:00:12.841547+00:00
-- url     : https://prove2.me/theorems/3d65c958-1a47-4164-8c2b-ac3718b0f313
-- title:
--   Mahler Prod: vdm
-- statement:
--   The Mahler Prod construction uses the vdm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerJetCoefficientMul.lean#L220-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerJetCoefficientMul.lean#L220-L240

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_a4.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerJetCoefficientMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MomN GlobalTheory.MomN.MahlerProd
open GlobalTheory.MomN
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
open MvPolynomial

theorem GlobalTheory.MomN.MahlerProd.vdm {σ : Type} (x y : MvPolynomial σ ℂ) (n : ℕ) :
    C ((n.factorial : ℂ)⁻¹) * Polynomial.aeval (x + y) (descPochhammer ℂ n) =
      ∑ a ∈ Finset.range (n + 1), (C ((a.factorial : ℂ)⁻¹) * Polynomial.aeval x (descPochhammer ℂ a)) *
        (C (((n - a).factorial : ℂ)⁻¹) * Polynomial.aeval y (descPochhammer ℂ (n - a))) := by sorry
