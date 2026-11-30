-- Prove2me | Theorems.hex_39.hex_8e.Thm_GlobalTheory_ColFilt_IsColumns_isFilt
-- name    : GlobalTheory.ColFilt.IsColumns.isFilt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:08:38.569135+00:00
-- url     : https://prove2.me/theorems/398e7e33-7b12-5a4a-b255-f978004679b4
-- title:
--   Is Columns: is Filt
-- statement:
--   The Is Columns construction uses the is Filt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveTotalOfColumns.lean#L251-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveTotalOfColumns.lean#L251-L284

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

theorem GlobalTheory.ColFilt.IsColumns.isFilt (hK : IsColumns K Col ι) [I.IsStrictlyGE 0] :
    IsFilt (dC K I) (fun p => dC (Col p) I) (van ι I) (restr ι I) := by sorry
