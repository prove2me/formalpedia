-- Prove2me | Theorems.hex_46.hex_bb.Thm_GlobalTheory_ColFilt_isColumns_terms
-- name    : GlobalTheory.ColFilt.isColumns_terms
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:09:24.718976+00:00
-- url     : https://prove2.me/theorems/46bb3cf6-2625-5547-bc0d-ca569336230b
-- title:
--   Col Filt: is Columns terms
-- statement:
--   The Col Filt construction uses the is Columns terms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveTotalOfColumns.lean#L388-L413
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveTotalOfColumns.lean#L388-L413

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveTotalOfColumns
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.ColFilt
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {K : CochainComplex C ℤ} {Col : ℤ → CochainComplex C ℤ} (ι : ∀ p k t, p + k = t → ((Col p).X k ⟶ K.X t))
  (I : CochainComplex C ℤ)
variable {ι}
variable (ι) {J : Type*} (Ij : J → CochainComplex C ℤ) (e : J → ℤ)
variable {ι}
variable [HasZeroObject C]

theorem GlobalTheory.ColFilt.isColumns_terms (L : CochainComplex C ℤ) [L.IsStrictlyLE 0] :
    IsColumns L (fun p => (CochainComplex.singleFunctor C 0).obj (L.X p)) (ιTerm L) := by sorry
