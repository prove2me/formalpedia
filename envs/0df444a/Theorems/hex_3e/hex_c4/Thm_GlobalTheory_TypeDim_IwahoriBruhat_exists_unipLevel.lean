-- Prove2me | Theorems.hex_3e.hex_c4.Thm_GlobalTheory_TypeDim_IwahoriBruhat_exists_unipLevel
-- name    : GlobalTheory.TypeDim.IwahoriBruhat.exists_unipLevel
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:10:48.946989+00:00
-- url     : https://prove2.me/theorems/3ec440c2-5e02-55fb-a32d-b32dad441658
-- title:
--   Iwahori Bruhat: exists unip Level
-- statement:
--   The Iwahori Bruhat construction uses the exists unip Level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MonomialOfClean.lean#L11-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MonomialOfClean.lean#L11-L37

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

theorem GlobalTheory.TypeDim.IwahoriBruhat.exists_unipLevel (A : Matrix (Fin n) (Fin n) k) (h1 : ∀ i j, valuation k (A i j) ≤ 1)
    (h2 : ∀ i j, j < i → valuation k (A i j) < 1) (h3 : ∀ i, A i i = 1) :
    ∃ u : unipLevel k n, (incl k n u).val = A := by sorry
