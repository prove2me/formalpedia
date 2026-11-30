-- Prove2me | Theorems.hex_03.hex_b1.Thm_GlobalTheory_InterpCurv_ddbar_form_interp
-- name    : GlobalTheory.InterpCurv.ddbar_form_interp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:40:00.308223+00:00
-- url     : https://prove2.me/theorems/03b1a77b-1a8f-4fb5-bd99-2f2d09fede63
-- title:
--   Interp Curv: ddbar form interp
-- statement:
--   The Interp Curv construction uses the ddbar form interp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdbarFormInterpolatedHermitian.lean#L60-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdbarFormInterpolatedHermitian.lean#L60-L98

import Mathlib
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_fe.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdbarFormInterpolatedHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.InterpCurv
variable {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n]

theorem GlobalTheory.InterpCurv.ddbar_form_interp {H₀ H : (ι → ℂ) → Matrix n n ℂ} {s : (ι → ℂ) → ℝ} {z : ι → ℂ}
    (hH₀ : MContDiffAt 2 H₀ z) (hH : MContDiffAt 2 H z) (hs : ContDiffAt ℝ 2 s z)
    (hh₀ : ∀ᶠ x in 𝓝 z, (H₀ x).IsHermitian) (hh : ∀ᶠ x in 𝓝 z, (H x).IsHermitian)
    (hu₀ : IsUnit (H₀ z).det) (hu : IsUnit (H z).det) (ξ : ι → ℂ) (v : n → ℂ) :
    ddbar (fun x => form (interp H₀ H s x) v v) z ξ ξ =
      ((1 - s z : ℝ) : ℂ) * ddbar (fun x => form (H₀ x) v v) z ξ ξ +
      (s z : ℂ) * ddbar (fun x => form (H x) v v) z ξ ξ +
      (form (H z) v v - form (H₀ z) v v) * leviForm s z ξ ξ +
      del (fun x => (s x : ℂ)) z ξ *
        (form (H z) v (conn H z ξ *ᵥ v) - form (H₀ z) v (conn H₀ z ξ *ᵥ v)) +
      starRingEnd ℂ (del (fun x => (s x : ℂ)) z ξ) *
        (form (H z) (conn H z ξ *ᵥ v) v - form (H₀ z) (conn H₀ z ξ *ᵥ v) v) := by sorry
