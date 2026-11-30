-- Prove2me | Theorems.hex_2a.hex_41.Thm_GlobalTheory_directSum_eq_zero_of_toModule_eq_zero
-- name    : GlobalTheory.directSum_eq_zero_of_toModule_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:48:42.282578+00:00
-- url     : https://prove2.me/theorems/2a41b58b-7ed3-597b-bb05-29d66aa10a9e
-- title:
--   Global Theory: direct Sum eq zero of to Module eq zero
-- statement:
--   The Global Theory construction uses the direct Sum eq zero of to Module eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NonemptyDirectSumEquivOfFinrankLe.lean#L11-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NonemptyDirectSumEquivOfFinrankLe.lean#L11-L101

import Mathlib
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_8c.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyDirectSumEquivOfFinrankLe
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
open GlobalTheory

theorem GlobalTheory.directSum_eq_zero_of_toModule_eq_zero {k G ι W : Type} [Field k] [Group G] [DecidableEq ι]
    {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [AddCommGroup W] [Module k W] (ρ : ∀ i, Representation k G (V i)) (σ : Representation k G W)
    (hirr : ∀ i, (ρ i).IsIrreducible)
    (hdis : ∀ i j, i ≠ j → ∀ φ : (ρ i).IntertwiningMap (ρ j), φ = 0)
    (Φ : (Representation.directSum ρ).IntertwiningMap σ)
    (hΦ : ∀ i (v : V i), Φ (DirectSum.lof k ι V i v) = 0 → v = 0) (s : Finset ι) :
    ∀ x : ⨁ i, V i, (∀ j, j ∉ s → x j = 0) → Φ x = 0 → x = 0 := by sorry
