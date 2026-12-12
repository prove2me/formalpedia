-- Prove2me | Theorems.hex_34.hex_67.Thm_CrystallinePoints_Pd_perf_of_lag
-- name    : CrystallinePoints.Pd.perf_of_lag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:11:47.034912+00:00
-- url     : https://prove2.me/theorems/34677868-9972-58b5-8d38-4f39cbfacd5a
-- title:
--   Pd: perf of lag
-- statement:
--   The Pd construction uses the perf of lag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/PoincareDeRhamDuality/DeRhamPerfectPairing/FinrankOfRankAtStalk.lean#L133-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/PoincareDeRhamDuality/DeRhamPerfectPairing/FinrankOfRankAtStalk.lean#L133-L159

import Mathlib
import Definitions.hex_f9.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernEqSumCupInvariantForms
import Definitions.hex_42.hex_c5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrystallinePull2SumCup_58eb8b9f79a66057
import Definitions.hex_d9.hex_a2.Def_Development_WeilBound_CoreStatements_PublishedTheorems_PoincareDeRhamDuality_DeRhamPerfectPairing_FinrankOfRankAtStalk
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_35.hex_d4.Thm_GlobalTheory_WeightGen_HasGen_iso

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

theorem CrystallinePoints.Pd.perf_of_lag {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (F : Submodule K V) (g : ℕ) (hV : Module.finrank K V = 2 * g) (hF : Module.finrank K F = g)
    (ψ : LinearMap.BilinForm K V) (alt : ψ.IsAlt) (iso : ∀ x ∈ F, ∀ y ∈ F, ψ x y = 0)
    (rad : ∀ x, (∀ f ∈ F, ψ f x = 0) → x ∈ F) : LinearMap.IsPerfPair ψ := by sorry
