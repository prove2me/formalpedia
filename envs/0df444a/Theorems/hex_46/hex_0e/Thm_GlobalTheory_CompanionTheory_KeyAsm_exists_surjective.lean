-- Prove2me | Theorems.hex_46.hex_0e.Thm_GlobalTheory_CompanionTheory_KeyAsm_exists_surjective
-- name    : GlobalTheory.CompanionTheory.KeyAsm.exists_surjective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T16:03:37.16823+00:00
-- url     : https://prove2.me/theorems/460e9df5-7167-5571-b0c6-f090f8516926
-- title:
--   Key Asm: exists surjective
-- statement:
--   The Key Asm construction uses the exists surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KeyPropositionOfComponents.lean#L36-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KeyPropositionOfComponents.lean#L36-L47

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_36.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfChar
import Definitions.hex_bb.hex_d4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_KFacts
import Definitions.hex_ab.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RregRep
import Definitions.hex_06.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KeyPropositionOfComponents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KeyAsm
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 PositivityTheory.RgDs PositivityTheory.RgDs.K
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.KeyAsm.exists_surjective {S : Type*} [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ S]
    {A : ℕ → Type*} [∀ m, AddCommGroup (A m)] [∀ m, Module ℂ (A m)] (f : ∀ m, A m →ₗ[ℂ] S)
    (hall : ∀ y, ∃ (m : ℕ) (a : A m), f m a = y)
    (hmono : ∀ m m', m ≤ m' → ∀ a : A m, ∃ a' : A m', f m' a' = f m a) :
    ∃ m, Function.Surjective (f m) := by sorry
