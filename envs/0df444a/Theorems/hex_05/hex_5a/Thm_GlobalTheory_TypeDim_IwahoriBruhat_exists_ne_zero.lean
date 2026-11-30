-- Prove2me | Theorems.hex_05.hex_5a.Thm_GlobalTheory_TypeDim_IwahoriBruhat_exists_ne_zero
-- name    : GlobalTheory.TypeDim.IwahoriBruhat.exists_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:43:12.455363+00:00
-- url     : https://prove2.me/theorems/055a7d70-16bb-5c55-a3a8-8722f108aa08
-- title:
--   Iwahori Bruhat: exists ne zero
-- statement:
--   The Iwahori Bruhat construction uses the exists ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MonomialOfClean.lean#L39-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MonomialOfClean.lean#L39-L42

import Mathlib
import Definitions.hex_68.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EvAtParabNeZero
import Definitions.hex_11.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MonomialOfClean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.CuspidalSupportClasses GlobalTheory.TypeDim ValuativeRel
open scoped TensorProduct
open GlobalTheory GlobalTheory.TypeDim GlobalTheory.TypeDim.IwahoriBruhat
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}

theorem GlobalTheory.TypeDim.IwahoriBruhat.exists_ne_zero (g : GL (Fin n) k) (i : Fin n) : ∃ j, g.val i j ≠ 0 := by sorry
