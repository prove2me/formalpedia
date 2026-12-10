-- Prove2me | Theorems.hex_32.hex_bd.Thm_GlobalTheory_CompanionTheory_PerfVB_rankAtStalk_eq_of_finrank_fibres
-- name    : GlobalTheory.CompanionTheory.PerfVB.rankAtStalk_eq_of_finrank_fibres
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T13:25:07.561317+00:00
-- url     : https://prove2.me/theorems/32bd2caf-3e18-5006-a380-cca994144952
-- title:
--   Perf VB: rank At Stalk eq of finrank fibres
-- statement:
--   The Perf VB construction uses the rank At Stalk eq of finrank fibres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantFibreRankStalkRank.lean#L6-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantFibreRankStalkRank.lean#L6-L19

import Definitions.hex_78.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftSemiTmul
import Definitions.hex_8d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantFibreRankStalkRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.PerfVB
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerfVB

theorem GlobalTheory.CompanionTheory.PerfVB.rankAtStalk_eq_of_finrank_fibres :
    ∀ (R K : Type) [CommRing R] [AddCommGroup K] [Module R K] [Module.Finite R K]
      [Module.Projective R K] (g : ℕ),
      (∀ (k : Type) [Field k] [Algebra R k], Module.finrank k (k ⊗[R] K) = g) →
      ∀ p : PrimeSpectrum R, Module.rankAtStalk K p = g := by sorry
