-- Prove2me | Theorems.hex_15.hex_81.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_finiteDimensional_of_slices_acdb2d7fd3fc
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_finiteDimensional_of_slices_acdb2d7fd3fc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:56:14.108573+00:00
-- url     : https://prove2.me/theorems/1581c0ed-ed69-52ea-9a27-193a5d5ac23b
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part finite Dimensional of slices acdb2d7fd3fc: P2 M Global Theory Companion Theory Hypotheses  Levi Part finite Dimensional of slices acdb2d7fd3fc
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part finite Dimensional of slices acdb2d7fd3fc construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part finite Dimensional of slices acdb2d7fd3fc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FiniteDimensionalOfSlices.lean#L79-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FiniteDimensionalOfSlices.lean#L79-L110

import Mathlib
import Definitions.hex_be.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MemFormsOnOfMemSpan
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.StdPar

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_finiteDimensional_of_slices_acdb2d7fd3fc {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} (A : ∀ i, Submodule ℂ (X i → ℂ))
    [∀ i, FiniteDimensional ℂ (A i)] (𝓕 : Set ((∀ i, X i) → ℂ))
    (h : ∀ f ∈ 𝓕, ∀ i x, (fun t => f (Function.update x i t)) ∈ A i) :
    FiniteDimensional ℂ (Submodule.span ℂ 𝓕) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«finiteDimensional_of_slices» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_finiteDimensional_of_slices_acdb2d7fd3fc
