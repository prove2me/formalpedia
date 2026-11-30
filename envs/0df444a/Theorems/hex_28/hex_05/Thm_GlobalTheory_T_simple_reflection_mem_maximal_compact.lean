-- Prove2me | Theorems.hex_28.hex_05.Thm_GlobalTheory_T_simple_reflection_mem_maximal_compact
-- name    : GlobalTheory.T.simple_reflection_mem_maximal_compact
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:08:32.001669+00:00
-- url     : https://prove2.me/theorems/2805906f-42bc-5035-ab4e-88042db0ba1d
-- title:
--   T: simple reflection mem maximal compact
-- statement:
--   The T construction uses the simple reflection mem maximal compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SimpleReflectionMemMaximalCompactStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SimpleReflectionMemMaximalCompactStatement.lean#L8-L9

import Mathlib
import Definitions.hex_b5.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SimpleReflectionMemMaximalCompact
import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_03.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeAntidiagFixed
import Definitions.hex_f1.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SimpleReflectionMemMaximalCompactStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SwapRoot
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.simple_reflection_mem_maximal_compact : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] (ϖ : L) (σ : L →+* L) (q n : ℕ) (hU : IsUnramInv ϖ σ q) (a : ℕ) (h : 2 * (a + 2) ≤ n), sR σ hU.1 a h ∈ KU σ n := by sorry
