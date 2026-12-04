-- Prove2me | Theorems.hex_23.hex_03.Thm_GlobalTheory_Pst_LetterDim_const_of_invariant
-- name    : GlobalTheory.Pst.LetterDim.const_of_invariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:16:15.018715+00:00
-- url     : https://prove2.me/theorems/230310ec-6354-5369-a744-8549a0341def
-- title:
--   Letter Dim: const of invariant
-- statement:
--   The Letter Dim construction uses the const of invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinrankLetterHomComp.lean#L180-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinrankLetterHomComp.lean#L180-L224

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResEqIff
import Definitions.hex_9a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankLetterHomComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module GlobalTheory.Pst
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.LetterDim
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Pst.LetterDim.const_of_invariant {L : Type} [Field L] [Algebra ℚ_[l] L] [FiniteDimensional ℚ_[l] L]
    (d : (L →ₐ[ℚ_[l]] Om l) → ℕ)
    (h1 : ∀ g : GQ l, (∀ c : ↥(MaximalUnramifiedExtension l), g c = c) → ∀ s, d ((g : Om l →ₐ[ℚ_[l]] Om l).comp s) = d s)
    (h2 : ∀ g : GQ l, (∀ c : ↥(MaximalUnramifiedExtension l), g c = frobUr l c) →
      ∀ s, d ((g : Om l →ₐ[ℚ_[l]] Om l).comp s) = d s) (s t : L →ₐ[ℚ_[l]] Om l) : d s = d t := by sorry
