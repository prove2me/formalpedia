-- Prove2me | Theorems.hex_13.hex_59.Thm_GlobalTheory_Branching_exists_ne_zero_map_eq_zero_of_weight_ne
-- name    : GlobalTheory.Branching.exists_ne_zero_map_eq_zero_of_weight_ne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:15:48.529339+00:00
-- url     : https://prove2.me/theorems/13591c7b-3427-5232-9543-fa40fb262c3f
-- title:
--   Branching: exists ne zero map eq zero of weight ne
-- statement:
--   The Branching construction uses the exists ne zero map eq zero of weight ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsNeZeroMapEqZeroOfWeightNe.lean#L51-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsNeZeroMapEqZeroOfWeightNe.lean#L51-L96

import Mathlib
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNeZeroMapEqZeroOfWeightNe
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
open GlobalTheory GlobalTheory.Branching

theorem GlobalTheory.Branching.exists_ne_zero_map_eq_zero_of_weight_ne (n : ℕ) (mu nu : DomWeight n) (hne : mu ≠ nu)
    (φ : (sqRep ℂ n mu).IntertwiningMap (sqRep ℂ n nu)) :
    ∃ f : nablaSq ℂ n mu, f ≠ 0 ∧ φ f = 0 := by sorry
