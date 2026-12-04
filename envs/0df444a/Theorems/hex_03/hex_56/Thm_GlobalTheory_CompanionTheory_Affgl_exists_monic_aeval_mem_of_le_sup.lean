-- Prove2me | Theorems.hex_03.hex_56.Thm_GlobalTheory_CompanionTheory_Affgl_exists_monic_aeval_mem_of_le_sup
-- name    : GlobalTheory.CompanionTheory.Affgl.exists_monic_aeval_mem_of_le_sup
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:28:25.566776+00:00
-- url     : https://prove2.me/theorems/0356cc05-7cf1-510b-9921-6ab87c6bee79
-- title:
--   Affgl: exists monic aeval mem of le sup
-- statement:
--   The Affgl construction uses the exists monic aeval mem of le sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsMonicAevalMemOfLeSup.lean#L8-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsMonicAevalMemOfLeSup.lean#L8-L37

import Mathlib
import Definitions.hex_4f.hex_79.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_CuspInvariantsFinite_CuspInvFin
import Definitions.hex_dc.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMonicAevalMemOfLeSup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Affgl

theorem GlobalTheory.CompanionTheory.Affgl.exists_monic_aeval_mem_of_le_sup {R : Type*} [Ring R] [Algebra ℂ R] (A : Subalgebra ℂ R)
    (V I : Submodule ℂ R) [FiniteDimensional ℂ V] (h : ∀ z ∈ A, z ∈ V ⊔ I) (z : R) (hz : z ∈ A) :
    ∃ p : Polynomial ℂ, p.Monic ∧ Polynomial.aeval z p ∈ I := by sorry
