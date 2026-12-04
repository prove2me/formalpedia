-- Prove2me | Theorems.hex_34.hex_84.Thm_GlobalTheory_CuspGeneric_avg_blk_last_eq_zero
-- name    : GlobalTheory.CuspGeneric.avg_blk_last_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:44:39.37205+00:00
-- url     : https://prove2.me/theorems/34847e7b-762f-5328-bd67-cb18636a6867
-- title:
--   Cusp Generic: avg blk last eq zero
-- statement:
--   The Cusp Generic construction uses the avg blk last eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CuspidalBlockAverageLastColumnEqZero.lean#L51-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CuspidalBlockAverageLastColumnEqZero.lean#L51-L97

import Mathlib
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Definitions.hex_d6.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalBlockAverageLastColumnEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep MeasureTheory
open GlobalTheory GlobalTheory.CuspGeneric

theorem GlobalTheory.CuspGeneric.avg_blk_last_eq_zero : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (F : GA E a → ℂ),
    Continuous F → (∀ (γ : GL (Fin a) E) (g : GA E a), F (ratGL E a γ * g) = F g) → GlobalTheory.CuspRep.IsCuspidal F →
    ∀ r : ℕ, 0 < r → r ≤ a - 1 → ∀ g : GA E a,
      GlobalTheory.CuspGeneric.avg (GlobalTheory.CuspGeneric.ratV E (GlobalTheory.CuspGeneric.UnipotentBlockColumnIndex a r (a - 1)))
        (fun x => F ((GlobalTheory.CuspGeneric.blkU x : GA E a) * g)) = 0 := by sorry
