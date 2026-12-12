-- Prove2me | Theorems.hex_2e.hex_6e.Thm_CrystallinePoints_Pd_finrank_of_rankAtStalk
-- name    : CrystallinePoints.Pd.finrank_of_rankAtStalk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:12:49.682514+00:00
-- url     : https://prove2.me/theorems/2e6eecab-9474-5b8e-9fad-65a17d8e1eb1
-- title:
--   Pd: finrank of rank At Stalk
-- statement:
--   The Pd construction uses the finrank of rank At Stalk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/PoincareDeRhamDuality/DeRhamPerfectPairing/FinrankOfRankAtStalk.lean#L161-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/PoincareDeRhamDuality/DeRhamPerfectPairing/FinrankOfRankAtStalk.lean#L161-L165

import Mathlib
import Definitions.hex_f9.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernEqSumCupInvariantForms
import Definitions.hex_42.hex_c5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrystallinePull2SumCup_58eb8b9f79a66057
import Definitions.hex_d9.hex_a2.Def_Development_WeilBound_CoreStatements_PublishedTheorems_PoincareDeRhamDuality_DeRhamPerfectPairing_FinrankOfRankAtStalk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechKS GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.Published Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open CrystallinePoints CrystallinePoints.Pd
open GlobalTheory.PolForm

theorem CrystallinePoints.Pd.finrank_of_rankAtStalk {K : Type} {V : Type*} [Field K] [AddCommGroup V] [Module K V] {g : ℕ}
    (h : ∀ p : PrimeSpectrum K, Module.rankAtStalk V p = g) : Module.finrank K V = g := by sorry
