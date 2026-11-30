-- Prove2me | Theorems.hex_16.hex_d3.Thm_GlobalTheory_CompanionTheory_Ar_Sl_SelfDualCovol_det_ne_zero_of_pos
-- name    : GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol.det_ne_zero_of_pos
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:11:26.528623+00:00
-- url     : https://prove2.me/theorems/16d3bd40-33eb-41de-832f-6c0ba114f19c
-- title:
--   Self Dual Covol: det ne zero of pos
-- statement:
--   The Self Dual Covol construction uses the det ne zero of pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FundamentalDomainRiemannForm.lean#L53-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FundamentalDomainRiemannForm.lean#L53-L59

import Mathlib
import Definitions.hex_5d.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FundamentalDomainRiemannForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol

theorem GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol.det_ne_zero_of_pos {g : ℕ} {Hm : Matrix (Fin g) (Fin g) ℂ}
    (hpos : ∀ z : Fin g → ℂ, z ≠ 0 → 0 < (z ⬝ᵥ Hm.mulVec (star z)).re) : Hm.det ≠ 0 := by sorry
