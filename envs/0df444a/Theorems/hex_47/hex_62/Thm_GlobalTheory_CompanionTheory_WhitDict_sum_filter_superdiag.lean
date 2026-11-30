-- Prove2me | Theorems.hex_47.hex_62.Thm_GlobalTheory_CompanionTheory_WhitDict_sum_filter_superdiag
-- name    : GlobalTheory.CompanionTheory.WhitDict.sum_filter_superdiag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:50:13.775415+00:00
-- url     : https://prove2.me/theorems/47626d51-6c68-53e8-a357-52cb40eac583
-- title:
--   Whit Dict: sum filter superdiag
-- statement:
--   The Whit Dict construction uses the sum filter superdiag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumFilterSuperdiag.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumFilterSuperdiag.lean#L7-L11

import Mathlib
import Definitions.hex_91.hex_f9.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_CuspGenericWhittaker_CuspGeneric
import Definitions.hex_62.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumFilterSuperdiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir.Whit
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhitDict

theorem GlobalTheory.CompanionTheory.WhitDict.sum_filter_superdiag {k : Type} [Field k] {n : ℕ} (M : Matrix (Fin n) (Fin n) k) :
    (∑ p : Fin n × Fin n with (p.2 : ℕ) = p.1 + 1, M p.1 p.2) =
      GroundTheory.Automorphic.Whittaker.superdiagSum M := by sorry
