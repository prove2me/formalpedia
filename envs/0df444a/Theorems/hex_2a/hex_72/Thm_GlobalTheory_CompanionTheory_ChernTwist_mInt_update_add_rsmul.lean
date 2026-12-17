-- Prove2me | Theorems.hex_2a.hex_72.Thm_GlobalTheory_CompanionTheory_ChernTwist_mInt_update_add_rsmul
-- name    : GlobalTheory.CompanionTheory.ChernTwist.mInt_update_add_rsmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:58:10.001744+00:00
-- url     : https://prove2.me/theorems/2a72208b-bed8-5e16-9200-43c18dc9ba3e
-- title:
--   Chern Twist: m Int update add rsmul
-- statement:
--   The Chern Twist construction uses the m Int update add rsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChernIntegralPolynomialGrowth.lean#L22-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChernIntegralPolynomialGrowth.lean#L22-L49

import Mathlib
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_f1.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsPresents_abafc9138d90d841
import Definitions.hex_ef.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralOfCombinedMetrics
import Definitions.hex_a0.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChernIntegralPolynomialGrowth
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
open CategoryTheory AlgebraicGeometry TopologicalSpace MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.Published.ArDegreeModel
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChernTwist
variable {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

theorem GlobalTheory.CompanionTheory.ChernTwist.mInt_update_add_rsmul (A : FinHolAtlas e X) (Φ : Fin e → LocPot X) (hΦ : ∀ i, IsPotential A (Φ i))
    (a : Fin e) (P Q : LocPot X) (hP : IsPotential A P) (hQ : IsPotential A Q) (t : ℝ) (g : X → ℝ)
    (hg : Continuous g) :
    mInt A (Function.update Φ a (P + Q.rsmul t)) g =
      mInt A (Function.update Φ a P) g + t * mInt A (Function.update Φ a Q) g := by sorry
