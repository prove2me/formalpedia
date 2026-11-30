-- Prove2me | Theorems.hex_47.hex_4b.Thm_GlobalTheory_CuspGeneric_ColSplit_posM_comp_symm
-- name    : GlobalTheory.CuspGeneric.ColSplit.posM_comp_symm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:31:43.89118+00:00
-- url     : https://prove2.me/theorems/474b717e-2092-553e-9a4c-860036023c7f
-- title:
--   Col Split: pos M comp symm
-- statement:
--   The Col Split construction uses the pos M comp symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PosMApplyNeZero.lean#L71-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PosMApplyNeZero.lean#L71-L74

import Mathlib
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_7a.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PosMApplyNeZero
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
open GlobalTheory GlobalTheory.CuspGeneric GlobalTheory.CuspGeneric.ColSplit
variable {R : Type} [CommRing R] {a : ℕ}

theorem GlobalTheory.CuspGeneric.ColSplit.posM_comp_symm {ι κ : Type} [Fintype ι] [Fintype κ] (p : ι → Fin a × Fin a) (τ : κ ≃ ι) (w : κ → R) :
    posM p (w ∘ τ.symm) = posM (p ∘ τ) w := by sorry
