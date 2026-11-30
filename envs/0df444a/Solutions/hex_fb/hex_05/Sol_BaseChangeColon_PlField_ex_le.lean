-- Prove2me | solution 1 for BaseChangeColon.PlField.ex_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:04:23.398208+00:00
-- url     : https://prove2.me/submissions/9fdf06d0-3f3c-43d0-a50a-24155fe05dba

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_4f.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PEventualValueFacts
import Definitions.hex_a0.hex_0b.Def_Development_WeilBound_CoreStatements_IdealCycleValues_IntNumLComapBaseExtension

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights.ModelLeaves
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm IsArithVar IsHorizontal mcPts mCoordIdeal IsIntersectionFamily IsIntersectionSystem IntersectionSystem ptsIntegral geoNum charOf recR arInt ChartBundle chartRing)
open BaseChangeColon BaseChangeColon.PlField
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
namespace BaseChangeColon.PlField
theorem _root_.solution {c : ∀ k, ι k} {n : ℕ} {d : (Σ k, ι k) →₀ ℕ} (h : ∀ k, n ≤ d ⟨k, c k⟩) : ex c n ≤ d := by
  classical
  rintro ⟨k, i⟩
  rw [ex, Finsupp.finsetSum_apply, Finset.sum_eq_single k]
  · rw [Finsupp.single_apply]
    split_ifs with h1
    · rw [← h1]; exact h k
    · exact Nat.zero_le _
  · intro k' _ hk
    rw [Finsupp.single_apply, if_neg]
    intro h1
    exact hk (congrArg Sigma.fst h1)
  · intro h1
    exact absurd (Finset.mem_univ k) h1
end BaseChangeColon.PlField
