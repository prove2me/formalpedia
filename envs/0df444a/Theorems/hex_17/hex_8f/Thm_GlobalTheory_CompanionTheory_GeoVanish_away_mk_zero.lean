-- Prove2me | Theorems.hex_17.hex_8f.Thm_GlobalTheory_CompanionTheory_GeoVanish_away_mk_zero
-- name    : GlobalTheory.CompanionTheory.GeoVanish.away_mk_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:48:13.995578+00:00
-- url     : https://prove2.me/theorems/178f1fcf-64b6-50b8-9d7c-8c539fb0cecc
-- title:
--   Geo Vanish: away mk zero
-- statement:
--   The Geo Vanish construction uses the away mk zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvalZeroOfMemHomogeneousIdeal.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvalZeroOfMemHomogeneousIdeal.lean#L14-L18

import Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
import Definitions.hex_50.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalZeroOfMemHomogeneousIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison.Pb
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GeoVanish
open HomogeneousLocalization MvPolynomial
variable {K : Type} [Field K] {N : ℕ}

theorem GlobalTheory.CompanionTheory.GeoVanish.away_mk_zero {x : MvPolynomial (Fin (N + 1)) K} (hx : x ∈ grK K N 1) (n : ℕ)
    (h0 : (0 : MvPolynomial (Fin (N + 1)) K) ∈ grK K N (n • 1)) :
    Away.mk (grK K N) hx n 0 h0 = 0 := by sorry
