-- Prove2me | Theorems.hex_47.hex_c3.Thm_GlobalTheory_CompanionTheory_KTypeCone_eq_zero_of_mem_orth
-- name    : GlobalTheory.CompanionTheory.KTypeCone.eq_zero_of_mem_orth
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:28:47.343134+00:00
-- url     : https://prove2.me/theorems/47c3581c-d6c2-55a1-bda1-9c265d844c23
-- title:
--   KType Cone: eq zero of mem orth
-- statement:
--   The KType Cone construction uses the eq zero of mem orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealKTypesInCone.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealKTypesInCone.lean#L26-L27

import Mathlib
import Definitions.hex_03.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_MuQMemHarmSet
import Definitions.hex_a5.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealKTypesInCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KTypeCone
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Formalism.REAL (GlRel KHighest)
variable {n : ℕ} {Y X : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

theorem GlobalTheory.CompanionTheory.KTypeCone.eq_zero_of_mem_orth {S : Submodule ℂ Y} {x : Y} (h : x ∈ S) (h' : x ∈ Sᗮ) : x = 0 := by sorry
