-- Prove2me | Theorems.hex_12.hex_f8.Thm_GlobalTheory_CompanionTheory_LatticeSum_tsum_prod_eq_pow
-- name    : GlobalTheory.CompanionTheory.LatticeSum.tsum_prod_eq_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:59:47.498194+00:00
-- url     : https://prove2.me/theorems/12f8fccc-4900-5f9d-a13f-1c9f32188512
-- title:
--   Lattice Sum: tsum prod eq pow
-- statement:
--   The Lattice Sum construction uses the tsum prod eq pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TsumProdEqPow.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TsumProdEqPow.lean#L11-L13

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

theorem GlobalTheory.CompanionTheory.LatticeSum.tsum_prod_eq_pow (g : ℤ → ℝ≥0∞) (n : ℕ) :
    ∑' m : Fin n → ℤ, ∏ i, g (m i) = (∑' k, g k) ^ n := by sorry
