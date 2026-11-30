-- Prove2me | Theorems.hex_21.hex_79.Thm_GlobalTheory_CuspGeneric_MirCol_blkU_mul
-- name    : GlobalTheory.CuspGeneric.MirCol.blkU_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:06:53.150132+00:00
-- url     : https://prove2.me/theorems/21792cbd-2456-5ede-b6fb-90509d7fd33c
-- title:
--   Mir Col: blk U mul
-- statement:
--   The Mir Col construction uses the blk U mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WhittakerCoefficientRationalMirabolicMul.lean#L120-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WhittakerCoefficientRationalMirabolicMul.lean#L120-L128

import Mathlib
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_09.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageMapLatticeEquivStatement
import Definitions.hex_af.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerCoefficientRationalMirabolicMul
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
open GlobalTheory.CuspGeneric.MirCol
variable {R : Type} [CommRing R] {a k : ℕ}

theorem GlobalTheory.CuspGeneric.MirCol.blkU_mul (γ : GL (Fin a) R)
    (hγ : ∀ i l : Fin a, k ≤ (i : ℕ) → γ.val i l = (1 : Matrix (Fin a) (Fin a) R) i l) (x : UnipotentBlockColumnIndex a k k → R) :
    blkU x * γ = γ * blkU (colAct (γ⁻¹).val x) := by sorry
