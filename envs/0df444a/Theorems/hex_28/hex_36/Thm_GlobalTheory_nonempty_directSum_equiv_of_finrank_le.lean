-- Prove2me | Theorems.hex_28.hex_36.Thm_GlobalTheory_nonempty_directSum_equiv_of_finrank_le
-- name    : GlobalTheory.nonempty_directSum_equiv_of_finrank_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:38:42.524944+00:00
-- url     : https://prove2.me/theorems/28364257-477b-5291-9e90-9de0a635faaa
-- title:
--   Global Theory: nonempty direct Sum equiv of finrank le
-- statement:
--   The Global Theory construction uses the nonempty direct Sum equiv of finrank le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NonemptyDirectSumEquivOfFinrankLe.lean#L103-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NonemptyDirectSumEquivOfFinrankLe.lean#L103-L128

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

theorem GlobalTheory.nonempty_directSum_equiv_of_finrank_le : ∀ (k G ι W : Type) [Field k] [Group G] [Finite ι] (V : ι → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)] [AddCommGroup W] [Module k W] [FiniteDimensional k W] (ρ : ∀ i, Representation k G (V i)) (σ : Representation k G W), (∀ i, (ρ i).IsIrreducible) → (∀ i j, i ≠ j → ∀ φ : (ρ i).IntertwiningMap (ρ j), φ = 0) → (∀ i, ∃ φ : (ρ i).IntertwiningMap σ, φ ≠ 0) → Module.finrank k W ≤ Module.finrank k (⨁ i, V i) → Nonempty ((Representation.directSum ρ).Equiv σ) := by sorry
