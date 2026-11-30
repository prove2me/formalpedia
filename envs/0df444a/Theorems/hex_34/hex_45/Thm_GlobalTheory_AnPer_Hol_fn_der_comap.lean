-- Prove2me | Theorems.hex_34.hex_45.Thm_GlobalTheory_AnPer_Hol_fn_der_comap
-- name    : GlobalTheory.AnPer.Hol.fn_der_comap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:18:28.895541+00:00
-- url     : https://prove2.me/theorems/34458b6f-ef11-448e-90d8-24ac6c5e03f6
-- title:
--   Hol: fn der comap
-- statement:
--   The Hol construction uses the fn der comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/FderivFnCongr.lean#L227-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/FderivFnCongr.lean#L227-L236

import Mathlib
import Definitions.hex_cf.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FderivFnCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open TopologicalSpace Filter Topology
open GlobalTheory GlobalTheory.AnPer
variable {E E' E'' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']
  [NormedAddCommGroup E''] [NormedSpace ℂ E'']
open GlobalTheory.AnPer.Hol
variable {W : Opens E} {W' : Opens E'} {W'' : Opens E''}
set_option autoImplicit false
open TopologicalSpace Filter Topology
variable {E E' E'' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']
  [NormedAddCommGroup E''] [NormedSpace ℂ E'']
variable {W : Opens E} {W' : Opens E'} {W'' : Opens E''}

theorem GlobalTheory.AnPer.Hol.fn_der_comap (Φ : E' → E) (hΦ : AnalyticOnNhd ℂ Φ W')
    (h : ∀ p ∈ W', Φ p ∈ W) (v : E') (f : _root_.GlobalTheory.AnPer.Hol W) {p : E'} (hp : p ∈ W') :
    (_root_.GlobalTheory.AnPer.Hol.der v (_root_.GlobalTheory.AnPer.Hol.comap Φ hΦ h f)).fn p =
      fderiv ℂ f.fn (Φ p) (fderiv ℂ Φ p v) := by sorry
