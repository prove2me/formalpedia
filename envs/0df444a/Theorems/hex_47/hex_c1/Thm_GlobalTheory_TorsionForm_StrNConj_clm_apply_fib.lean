-- Prove2me | Theorems.hex_47.hex_c1.Thm_GlobalTheory_TorsionForm_StrNConj_clm_apply_fib
-- name    : GlobalTheory.TorsionForm.StrNConj.clm_apply_fib
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:56:09.950368+00:00
-- url     : https://prove2.me/theorems/47c1bc4b-f052-5abc-a72f-f2e2a2e4521e
-- title:
--   Str NConj: clm apply fib
-- statement:
--   The Str NConj construction uses the clm apply fib property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiberConjugationStripInvariant.lean#L283-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiberConjugationStripInvariant.lean#L283-L290

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_d0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapCompStatement
import Definitions.hex_52.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapOneStatement
import Definitions.hex_46.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiberConjugationStripInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.StrNConj
variable {n g : ℕ}

theorem GlobalTheory.TorsionForm.StrNConj.clm_apply_fib (a : Matrix (Fin g) (Fin g) ℂ) (K : Ext (n + n + g) →L[ℂ] Ext (n + n + g))
    (I : Finset (Fin g)) (T' : Finset (Fin (n + n + g))) :
    K (genProd (fibMat n a) (join ∅ I)) T' =
      ∑ J, genProd (fibMat n a) (join ∅ I) (join ∅ J) * K (Pi.single (join ∅ J) 1) T' := by sorry
