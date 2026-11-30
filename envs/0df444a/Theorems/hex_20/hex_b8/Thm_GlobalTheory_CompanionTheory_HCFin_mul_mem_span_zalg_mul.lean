-- Prove2me | Theorems.hex_20.hex_b8.Thm_GlobalTheory_CompanionTheory_HCFin_mul_mem_span_zalg_mul
-- name    : GlobalTheory.CompanionTheory.HCFin.mul_mem_span_zalg_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:00:45.940244+00:00
-- url     : https://prove2.me/theorems/20b87f35-61c3-5b68-84c2-28a844a943d9
-- title:
--   HCFin: mul mem span zalg mul
-- statement:
--   The HCFin construction uses the mul mem span zalg mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AutomorphicFormsFiniteGLOfGenFin.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AutomorphicFormsFiniteGLOfGenFin.lean#L8-L17

import Definitions.hex_a8.hex_c7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_GenSpace
import Definitions.hex_a9.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AutomorphicFormsFiniteGLOfGenFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HCFin
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.CompanionTheory.HCFin.mul_mem_span_zalg_mul {J : Set (Module.End ℂ (Sm E a))} {x : Module.End ℂ (Sm E a)} (hx : x ∈ Zalg E a)
    {s : Module.End ℂ (Sm E a)} (hs : s ∈ Submodule.span ℂ {y | ∃ x ∈ Zalg E a, ∃ j ∈ J, y = x * j}) :
    x * s ∈ Submodule.span ℂ {y | ∃ x ∈ Zalg E a, ∃ j ∈ J, y = x * j} := by sorry
