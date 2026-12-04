-- Prove2me | Theorems.hex_18.hex_20.Thm_GlobalTheory_T_finite_torsion_centralizer_alt
-- name    : GlobalTheory.T.finite_torsion_centralizer_alt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T19:33:44.823304+00:00
-- url     : https://prove2.me/theorems/1820732c-2190-5628-a20d-1245cbbc2cc4
-- title:
--   T: finite torsion centralizer alt
-- statement:
--   The T construction uses the finite torsion centralizer alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteTorsionCentralizerStatement.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteTorsionCentralizerStatement.lean#L10-L12

import Mathlib
import Definitions.hex_bb.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteTorsionCentralizer
import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_83.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteTorsionCentralizerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_torsion_centralizer_alt : ∀ (E : Type) [Field E] [NumberField E] (n : ℕ) (N : GL (Fin n) E), N.val.charpoly.Separable →
  {g : GL (Fin n) E | g * N = N * g ∧ IsOfFinOrder g}.Finite := by sorry
