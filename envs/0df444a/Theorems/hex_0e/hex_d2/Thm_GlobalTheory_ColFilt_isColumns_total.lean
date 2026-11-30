-- Prove2me | Theorems.hex_0e.hex_d2.Thm_GlobalTheory_ColFilt_isColumns_total
-- name    : GlobalTheory.ColFilt.isColumns_total
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:09:52.016235+00:00
-- url     : https://prove2.me/theorems/0ed2657f-0c22-55aa-bc51-dbca584e0502
-- title:
--   Col Filt: is Columns total
-- statement:
--   The Col Filt construction uses the is Columns total property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveTotalOfColumns.lean#L345-L365
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveTotalOfColumns.lean#L345-L365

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

theorem GlobalTheory.ColFilt.isColumns_total (D : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    [D.HasTotal (ComplexShape.up ℤ)] (hD : ∀ p k, 0 < p ∨ 0 < k → IsZero ((D.X p).X k)) :
    IsColumns (D.total (ComplexShape.up ℤ)) D.X (fun p k t h => D.ιTotal (ComplexShape.up ℤ) p k t h) := by sorry
