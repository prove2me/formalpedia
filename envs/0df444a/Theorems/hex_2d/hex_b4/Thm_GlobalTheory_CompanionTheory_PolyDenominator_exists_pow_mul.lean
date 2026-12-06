-- Prove2me | Theorems.hex_2d.hex_b4.Thm_GlobalTheory_CompanionTheory_PolyDenominator_exists_pow_mul
-- name    : GlobalTheory.CompanionTheory.PolyDenominator.exists_pow_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T20:15:19.878066+00:00
-- url     : https://prove2.me/theorems/2db4c283-bb7c-563e-9cb2-f5cc8b85a4fd
-- title:
--   Poly Denominator: exists pow mul
-- statement:
--   The Poly Denominator construction uses the exists pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinGluing.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinGluing.lean#L10-L12

import Mathlib
import Definitions.hex_42.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_IwasawaUnipotent_IwaU
import Definitions.hex_73.hex_7b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_GaloisBoundFirst
import Definitions.hex_c0.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinGluing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set
open PositivityTheory.Rg.SwEis
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PolyDenominator

theorem GlobalTheory.CompanionTheory.PolyDenominator.exists_pow_mul (B : ℂ → ℂ) (hB : Differentiable ℂ B) (hz : ∃ z, B z ≠ 0) (a : ℂ) :
    ∃ (k : ℕ) (v : ℂ → ℂ), Differentiable ℂ v ∧ v a ≠ 0 ∧ ∀ z, B z = (z - a) ^ k * v z := by sorry
