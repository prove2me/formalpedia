-- Prove2me | Theorems.hex_06.hex_35.Thm_GlobalTheory_PSer_Uniq_exists_strict_max
-- name    : GlobalTheory.PSer.Uniq.exists_strict_max
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:41:10.413943+00:00
-- url     : https://prove2.me/theorems/063504d3-7c16-5a6e-86ea-d4aa7b03653d
-- title:
--   Uniq: exists strict max
-- statement:
--   The Uniq construction uses the exists strict max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniqueMaxTermUntiltFrobeniusSeries.lean#L10-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniqueMaxTermUntiltFrobeniusSeries.lean#L10-L60

import Mathlib
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_4f.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueMaxTermUntiltFrobeniusSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.Per GlobalTheory.PSer
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PSer GlobalTheory.PSer.Uniq

theorem GlobalTheory.PSer.Uniq.exists_strict_max (f d : ℤ → ℝ) (hd : ∀ n, f (n + 1) = f n + d n) (hanti : StrictAnti d)
    (hne : ∀ n, d n ≠ 0) (hpos : ∃ m, 0 < d m) (hneg : ∃ m, d m < 0) :
    ∃ n₀ : ℤ, ∀ n : ℤ, n ≠ n₀ → f n < f n₀ := by sorry
