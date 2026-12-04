-- Prove2me | Theorems.hex_3e.hex_95.Thm_GlobalTheory_CompanionTheory_LatticeSum_wt_nonneg
-- name    : GlobalTheory.CompanionTheory.LatticeSum.wt_nonneg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:59:51.642384+00:00
-- url     : https://prove2.me/theorems/3e95867d-4b97-5295-8c43-462a6721dffc
-- title:
--   Lattice Sum: wt nonneg
-- statement:
--   The Lattice Sum construction uses the wt nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TsumProdEqPow.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TsumProdEqPow.lean#L17-L18

import Mathlib
import Definitions.hex_10.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_ThetaBasic
import Definitions.hex_db.hex_b4.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTailExtra
import Definitions.hex_5f.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TsumProdEqPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatticeSum

theorem GlobalTheory.CompanionTheory.LatticeSum.wt_nonneg (k : ℤ) : 0 ≤ wt k := by sorry
