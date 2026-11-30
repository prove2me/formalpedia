-- Prove2me | Theorems.hex_19.hex_bf.Thm_GlobalTheory_ColFilt_restr_v
-- name    : GlobalTheory.ColFilt.restr_v
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:08:37.987775+00:00
-- url     : https://prove2.me/theorems/19bf7aff-9cac-5ffa-9dc1-10a8107a23fc
-- title:
--   Col Filt: restr v
-- statement:
--   The Col Filt construction uses the restr v property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveTotalOfColumns.lean#L223-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveTotalOfColumns.lean#L223-L225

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

theorem GlobalTheory.ColFilt.restr_v (p n m : ℤ) (h : n + p = m) (α : Cochain K I n) (k t q : ℤ) (ht : p + k = t) (hq : k + m = q)
    (hq' : t + n = q) : (restr ι I p n m h α).v k q hq = ι p k t ht ≫ α.v t q hq' := by sorry
