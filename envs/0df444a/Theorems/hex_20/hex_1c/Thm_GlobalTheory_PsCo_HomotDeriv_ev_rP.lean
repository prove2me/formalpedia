-- Prove2me | Theorems.hex_20.hex_1c.Thm_GlobalTheory_PsCo_HomotDeriv_ev_rP
-- name    : GlobalTheory.PsCo.HomotDeriv.ev_rP
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:16:37.172407+00:00
-- url     : https://prove2.me/theorems/201ccd0f-addc-5b0a-bb0b-6437957fb4fe
-- title:
--   Homot Deriv: ev r P
-- statement:
--   The Homot Deriv construction uses the ev r P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScaledKoszulTestFamilyHasDerivAtScale.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScaledKoszulTestFamilyHasDerivAtScale.lean#L9-L15

import Mathlib
import Definitions.hex_d9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TCoefMInMMul
import Definitions.hex_7b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledKoszulTestFamilyHasDerivAtScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.PsCo.Pc1 GlobalTheory.PsCo.Pc1.A
noncomputable section
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.HomotDeriv

theorem GlobalTheory.PsCo.HomotDeriv.ev_rP {n : ℕ} (ε : Fin n → Bool) (g : Mat n) : ev g (rP ε) = ((rM ε g : ℝ) : ℂ) := by sorry
