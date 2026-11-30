-- Prove2me | Theorems.hex_3a.hex_f0.Thm_GlobalTheory_ColFilt_mk_eq_mk_iff
-- name    : GlobalTheory.ColFilt.mk_eq_mk_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:08:42.65134+00:00
-- url     : https://prove2.me/theorems/3af06217-a8e1-5fd5-a1f8-c07c85a0e9a6
-- title:
--   Col Filt: mk eq mk iff
-- statement:
--   The Col Filt construction uses the mk eq mk iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveTotalOfColumns.lean#L120-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveTotalOfColumns.lean#L120-L123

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
variable {J : Type*} {K K' I' : CochainComplex C ℤ} {I : J → CochainComplex C ℤ} {e : J → ℤ}
  (Φ : ∀ n, (∀ j, Cochain K (I j) (n - e j)) →+ Cochain K' I' n)

theorem GlobalTheory.ColFilt.mk_eq_mk_iff {n : ℤ} (a b : Cocycle K' I' n) (m : ℤ) (h : m + 1 = n) :
    CohomologyClass.mk a = CohomologyClass.mk b ↔ ∃ w : Cochain K' I' m, δ m n w = a.1 - b.1 := by sorry
