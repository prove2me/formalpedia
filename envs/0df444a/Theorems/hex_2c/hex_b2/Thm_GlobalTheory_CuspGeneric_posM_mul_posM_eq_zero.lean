-- Prove2me | Theorems.hex_2c.hex_b2.Thm_GlobalTheory_CuspGeneric_posM_mul_posM_eq_zero
-- name    : GlobalTheory.CuspGeneric.posM_mul_posM_eq_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:26:35.30819+00:00
-- url     : https://prove2.me/theorems/2cb2e5c0-2382-56c5-b246-c6172b20015d
-- title:
--   Cusp Generic: pos M mul pos M eq zero
-- statement:
--   The Cusp Generic construction uses the pos M mul pos M eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ColumnWhittakerTransformKeepsLaterLaw.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ColumnWhittakerTransformKeepsLaterLaw.lean#L31-L36

import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_b6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ColumnWhittakerTransformKeepsLaterLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
noncomputable section
open GlobalTheory GlobalTheory.CuspGeneric
variable {R : Type} [CommRing R] {a : ℕ}

theorem GlobalTheory.CuspGeneric.posM_mul_posM_eq_zero {ι κ : Type} [Fintype ι] [Fintype κ] {p : ι → Fin a × Fin a}
    {q : κ → Fin a × Fin a} (h : ∀ s t, (p s).2 ≠ (q t).1) (x : ι → R) (y : κ → R) :
    posM p x * posM q y = 0 := by sorry
