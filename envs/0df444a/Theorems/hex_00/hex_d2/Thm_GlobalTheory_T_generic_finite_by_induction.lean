-- Prove2me | Theorems.hex_00.hex_d2.Thm_GlobalTheory_T_generic_finite_by_induction
-- name    : GlobalTheory.T.generic_finite_by_induction
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:33:05.56113+00:00
-- url     : https://prove2.me/theorems/00d2201a-1a01-5b37-bfaa-a6bd50aaffd9
-- title:
--   T: generic finite by induction
-- statement:
--   The T construction uses the generic finite by induction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GenericFiniteByInductionStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GenericFiniteByInductionStatement.lean#L6-L7

import Mathlib
import Definitions.hex_51.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenericFiniteByInduction
import Definitions.hex_a8.hex_c7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_GenSpace
import Definitions.hex_83.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenericFiniteByInductionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.generic_finite_by_induction : (∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), CuspFin E a) → (∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), (∀ b < a, GenFin E b) → ∀ r, 0 < r → r < a → CTFin E a r) → ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), GenFin E a := by sorry
