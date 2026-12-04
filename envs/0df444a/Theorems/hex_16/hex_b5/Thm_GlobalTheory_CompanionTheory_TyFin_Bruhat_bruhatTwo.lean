-- Prove2me | Theorems.hex_16.hex_b5.Thm_GlobalTheory_CompanionTheory_TyFin_Bruhat_bruhatTwo
-- name    : GlobalTheory.CompanionTheory.TyFin.Bruhat.bruhatTwo
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T12:17:29.903802+00:00
-- url     : https://prove2.me/theorems/16b5d780-3e3d-4a9b-afd8-c3454bc6ea4b
-- title:
--   Bruhat: bruhat Two
-- statement:
--   The Bruhat construction uses the bruhat Two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BruhatDecompositionTwoBlocks.lean#L97-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BruhatDecompositionTwoBlocks.lean#L97-L99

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

theorem GlobalTheory.CompanionTheory.TyFin.Bruhat.bruhatTwo : ReciprocityTheory.Ty.Fin.St.BruhatTwo := by sorry
