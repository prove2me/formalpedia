-- Prove2me | Theorems.hex_44.hex_8c.Thm_GlobalTheory_T_hasSomeLevelOver_compGLTwoPosRat
-- name    : GlobalTheory.T.hasSomeLevelOver_compGLTwoPosRat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:07:41.912103+00:00
-- url     : https://prove2.me/theorems/448c8d2a-97a6-5e35-9deb-d4da57441e60
-- title:
--   T: has Some Level Over comp GLTwo Pos Rat
-- statement:
--   The T construction uses the has Some Level Over comp GLTwo Pos Rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HasSomeLevelOverCompGLTwoPosRatStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HasSomeLevelOverCompGLTwoPosRatStatement.lean#L12-L13

import Mathlib
import Definitions.hex_2e.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSomeLevelOverCompGLTwoPosRat
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_b5.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSomeLevelOverCompGLTwoPosRatStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hasSomeLevelOver_compGLTwoPosRat : ∀ (E : Subring ℂ) (g : GQ) (f : ℍ → ℂ), (∀ x : ℚ, Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) ∈ E) → InR E f → InR E (GlobalTheory.FN.cmp g f) := by sorry
