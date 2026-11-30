-- Prove2me | Theorems.hex_16.hex_b6.Thm_GlobalTheory_Branching_AddColumn_colAddGen_rename_castSucc
-- name    : GlobalTheory.Branching.AddColumn.colAddGen_rename_castSucc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T10:07:19.824057+00:00
-- url     : https://prove2.me/theorems/16b6382b-fd26-4ecb-90a3-987b8966a571
-- title:
--   Add Column: col Add Gen rename cast Succ
-- statement:
--   The Add Column construction uses the col Add Gen rename cast Succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ColAddGenRenameCastSucc.lean#L27-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ColAddGenRenameCastSucc.lean#L27-L40

import Mathlib
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_23.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ColAddGenRenameCastSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility GlobalTheory.Branching
open Formalism.MainNotions.PrimeDegreeVariant (embGL Interlace)
open scoped DirectSum
open GlobalTheory GlobalTheory.Branching GlobalTheory.Branching.AddColumn

theorem GlobalTheory.Branching.AddColumn.colAddGen_rename_castSucc (R : Type*) [CommRing R] {r n : ℕ} (l j : Fin n)
    (f : MvPolynomial (Fin r × Fin n) R) :
    colAddGen R l.castSucc j.castSucc
        (rename (Prod.map id Fin.castSucc : Fin r × Fin n → Fin r × Fin (n + 1)) f) =
      rename (Option.map (Prod.map id Fin.castSucc)) (colAddGen R l j f) := by sorry
