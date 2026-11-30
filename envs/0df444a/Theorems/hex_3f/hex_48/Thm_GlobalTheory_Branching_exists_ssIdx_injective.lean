-- Prove2me | Theorems.hex_3f.hex_48.Thm_GlobalTheory_Branching_exists_ssIdx_injective
-- name    : GlobalTheory.Branching.exists_ssIdx_injective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:34:43.421621+00:00
-- url     : https://prove2.me/theorems/3f483bfa-68fd-5f6e-9442-10c50e78b7a7
-- title:
--   Branching: exists ss Idx injective
-- statement:
--   The Branching construction uses the exists ss Idx injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsSsIdxInjective.lean#L176-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsSsIdxInjective.lean#L176-L202

import Mathlib
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_58.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSsIdxInjective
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
noncomputable section
open GlobalTheory GlobalTheory.Branching
open SsInj

theorem GlobalTheory.Branching.exists_ssIdx_injective : ∀ (n N : ℕ) (h : n + 1 = N) (lam : DomWeight N),
    ∃ F : ssIdx N N lam.natW → (Σ mu : Below h lam, ssIdx n n mu.1.natW), Function.Injective F := by sorry
