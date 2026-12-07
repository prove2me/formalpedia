-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.TyFin.Bruhat.pm_eq_permGL
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:55:07.006551+00:00
-- url     : https://prove2.me/submissions/51063d17-8669-4a6a-9c8b-066d378805fb

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_c4.hex_a7.Def_GroundTheory_AutomorphicForms_FiniteBruhat
import Definitions.hex_d6.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BruhatDecompositionTwoBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Ty.Fin Formalism.IrreducibleCountingLemmas.TYPES GroundTheory.Automorphic
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TyFin GlobalTheory.CompanionTheory.TyFin.Bruhat
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {n : ℕ}
theorem solution (σ : Equiv.Perm (Fin n)) : pm K σ = permGL K σ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
