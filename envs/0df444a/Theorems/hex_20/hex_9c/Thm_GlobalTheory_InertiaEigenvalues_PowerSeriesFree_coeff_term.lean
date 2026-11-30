-- Prove2me | Theorems.hex_20.hex_9c.Thm_GlobalTheory_InertiaEigenvalues_PowerSeriesFree_coeff_term
-- name    : GlobalTheory.InertiaEigenvalues.PowerSeriesFree.coeff_term
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:55:06.57041+00:00
-- url     : https://prove2.me/theorems/209c918e-eb13-5d99-899c-ac11872ca555
-- title:
--   Power Series Free: coeff term
-- statement:
--   The Power Series Free construction uses the coeff term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PowerSeriesExistsUniqueDecompOverFrobeniusLikeEn.lean#L6-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PowerSeriesExistsUniqueDecompOverFrobeniusLikeEn.lean#L6-L15

import Mathlib
import Definitions.hex_d6.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowerSeriesExistsUniqueDecompOverFrobeniusLikeEn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped PowerSeries Pointwise
open GlobalTheory GlobalTheory.InertiaEigenvalues GlobalTheory.InertiaEigenvalues.PowerSeriesFree

theorem GlobalTheory.InertiaEigenvalues.PowerSeriesFree.coeff_term {O : Type} [CommRing O] (l : ℕ) (φ : O⟦X⟧ →ₐ[O] O⟦X⟧)
    (hφ : ∀ (f : O⟦X⟧) (m : ℕ), PowerSeries.coeff m (φ f) = if l ∣ m then PowerSeries.coeff (m / l) f else 0)
    (j m : ℕ) (g : O⟦X⟧) :
    PowerSeries.coeff m (PowerSeries.X ^ j * φ g) =
      if j ≤ m ∧ l ∣ (m - j) then PowerSeries.coeff ((m - j) / l) g else 0 := by sorry
