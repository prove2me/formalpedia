-- Prove2me | Theorems.hex_2d.hex_f2.Thm_GlobalTheory_TorsionForm_StrNConj_genProd_join
-- name    : GlobalTheory.TorsionForm.StrNConj.genProd_join
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:56:32.279214+00:00
-- url     : https://prove2.me/theorems/2df2bc6d-e048-5c2f-b1aa-48f37ee8805f
-- title:
--   Str NConj: gen Prod join
-- statement:
--   The Str NConj construction uses the gen Prod join property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiberConjugationStripInvariant.lean#L191-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiberConjugationStripInvariant.lean#L191-L248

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

theorem GlobalTheory.TorsionForm.StrNConj.genProd_join (a : Matrix (Fin g) (Fin g) ℂ) (S' : Finset (Fin (n + n))) (J : Finset (Fin g)) :
    ∀ (S : Finset (Fin (n + n))) (I : Finset (Fin g)), genProd (fibMat n a) (join S' J) (join S I) =
      if S' = S then genProd (fibMat n a) (join ∅ J) (join ∅ I) else 0 := by sorry
