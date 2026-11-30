-- Prove2me | Theorems.hex_11.hex_ee.Thm_GlobalTheory_TorsionForm_StrNConj_genProd_fib_support
-- name    : GlobalTheory.TorsionForm.StrNConj.genProd_fib_support
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:56:15.118951+00:00
-- url     : https://prove2.me/theorems/11ee5937-624f-5e27-a3fb-e66153a35c96
-- title:
--   Str NConj: gen Prod fib support
-- statement:
--   The Str NConj construction uses the gen Prod fib support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiberConjugationStripInvariant.lean#L160-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiberConjugationStripInvariant.lean#L160-L184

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

theorem GlobalTheory.TorsionForm.StrNConj.genProd_fib_support (a : Matrix (Fin g) (Fin g) ℂ) (J : Finset (Fin g)) :
    ∀ T : Finset (Fin (n + n + g)), genProd (fibMat n a) (join ∅ J) T ≠ 0 →
      ∀ s : Fin (n + n), Fin.castAdd g s ∉ T := by sorry
