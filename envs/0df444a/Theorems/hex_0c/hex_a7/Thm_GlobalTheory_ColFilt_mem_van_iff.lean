-- Prove2me | Theorems.hex_0c.hex_a7.Thm_GlobalTheory_ColFilt_mem_van_iff
-- name    : GlobalTheory.ColFilt.mem_van_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:09:30.436774+00:00
-- url     : https://prove2.me/theorems/0ca78679-f14b-5e0e-878c-31e63b801fff
-- title:
--   Col Filt: mem van iff
-- statement:
--   The Col Filt construction uses the mem van iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveTotalOfColumns.lean#L242-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveTotalOfColumns.lean#L242-L249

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

theorem GlobalTheory.ColFilt.mem_van_iff {p n : ℤ} (α : Cochain K I n) :
    α ∈ van ι I p n ↔ ∀ c, p < c → restr ι I c n (n + c) rfl α = 0 := by sorry
