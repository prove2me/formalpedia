-- Prove2me | Theorems.hex_07.hex_84.Thm_GlobalTheory_FrobIdealDeg_comps_spec
-- name    : GlobalTheory.FrobIdealDeg.comps_spec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T17:11:39.355989+00:00
-- url     : https://prove2.me/theorems/07842a80-7f0a-5d50-b7cb-fa81b8a1d5b1
-- title:
--   Frob Ideal Deg: comps spec
-- statement:
--   The Frob Ideal Deg construction uses the comps spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusIdealDegreeBound.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusIdealDegreeBound.lean#L17-L19

import Mathlib
import Definitions.hex_c3.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowerSeriesExistsUniqueDecompOverFrobeniusLikeEnStatement
import Definitions.hex_b8.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusIdealDegreeBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped PowerSeries Pointwise
open GlobalTheory GlobalTheory.FrobIdealDeg
open PowerSeries
variable {O : Type} [CommRing O] (l : ℕ) (hl : 2 ≤ l) (φ : O⟦X⟧ →ₐ[O] O⟦X⟧)
  (hφ : ∀ (f : O⟦X⟧) (m : ℕ), PowerSeries.coeff m (φ f) =
    if l ∣ m then PowerSeries.coeff (m / l) f else 0)
include hφ

theorem GlobalTheory.FrobIdealDeg.comps_spec (f : O⟦X⟧) :
    f = ∑ j : Fin l, PowerSeries.X ^ j.val * φ (comps l hl φ hφ f j) := by sorry
