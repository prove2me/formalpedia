-- Prove2me | Theorems.hex_13.hex_1d.Thm_GlobalTheory_CuspGeneric_avg_sum_index
-- name    : GlobalTheory.CuspGeneric.avg_sum_index
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:16:38.368651+00:00
-- url     : https://prove2.me/theorems/131d6689-f69f-595c-98ef-9c5bd4aaf9e7
-- title:
--   Cusp Generic: avg sum index
-- statement:
--   The Cusp Generic construction uses the avg sum index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/QuotientAverageSumIndexFubini.lean#L37-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/QuotientAverageSumIndexFubini.lean#L37-L69

import Mathlib
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_09.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageMapLatticeEquivStatement
import Definitions.hex_8d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageProdFubiniStatement
import Definitions.hex_da.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageSumIndexFubini
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
open GlobalTheory GlobalTheory.CuspGeneric

theorem GlobalTheory.CuspGeneric.avg_sum_index : ∀ (E : Type) [Field E] [NumberField E] (ι κ : Type) [Fintype ι] [Fintype κ]
    (Φ : (ι ⊕ κ → Ad E) → ℂ), Per (ratV E (ι ⊕ κ)) Φ →
    avg (ratV E (ι ⊕ κ)) Φ = avg (ratV E ι) (fun x => avg (ratV E κ) (fun y => Φ (Sum.elim x y))) := by sorry
