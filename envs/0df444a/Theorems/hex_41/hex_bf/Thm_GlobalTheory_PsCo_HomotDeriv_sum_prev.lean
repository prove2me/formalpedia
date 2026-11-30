-- Prove2me | Theorems.hex_41.hex_bf.Thm_GlobalTheory_PsCo_HomotDeriv_sum_prev
-- name    : GlobalTheory.PsCo.HomotDeriv.sum_prev
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:16:41.065632+00:00
-- url     : https://prove2.me/theorems/41bfa0f8-396a-5640-b775-63652fcb687d
-- title:
--   Homot Deriv: sum prev
-- statement:
--   The Homot Deriv construction uses the sum prev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScaledKoszulTestFamilyHasDerivAtScale.lean#L56-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScaledKoszulTestFamilyHasDerivAtScale.lean#L56-L60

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

theorem GlobalTheory.PsCo.HomotDeriv.sum_prev {n : ℕ} (g : Mat n) (N : ℕ) (a : ℕ → ℂ) (q : ℕ → Poly n) (hq : q N = 0) (R : ℂ) :
    ∑ k ∈ Finset.range (N + 1), a (k + 1) * (R * ev g (prev q k)) =
      ∑ k ∈ Finset.range (N + 1), a (k + 1 + 1) * (R * ev g (q k)) := by sorry
