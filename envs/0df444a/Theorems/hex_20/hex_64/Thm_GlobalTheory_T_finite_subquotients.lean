-- Prove2me | Theorems.hex_20.hex_64.Thm_GlobalTheory_T_finite_subquotients
-- name    : GlobalTheory.T.finite_subquotients
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:06:53.577387+00:00
-- url     : https://prove2.me/theorems/20649590-a477-5d76-b086-2359ef82da21
-- title:
--   T: finite subquotients
-- statement:
--   The T construction uses the finite subquotients property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteSubquotientsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteSubquotientsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_91.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSubquotients
import Definitions.hex_9b.hex_30.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SubOfEig
import Definitions.hex_94.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSubquotientsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SmGL GlobalTheory.PRep PositivityTheory.Rg.BcN.F2
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_subquotients : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (ι : Type) [Fintype ι] [DecidableEq ι], FinSubq F ι := by sorry
