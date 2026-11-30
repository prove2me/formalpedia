-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Conj.pairHL_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:52:41.458225+00:00
-- url     : https://prove2.me/submissions/cd08765b-c7e4-4679-aac2-ed10a0c1f8c2

import Mathlib
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_21.hex_f5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasSubstEv
import Definitions.hex_7e.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_BetaInt
import Definitions.hex_c8.hex_ad.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_HStable
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_CoeffSyGauge
import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Theorems.hex_09.hex_f1.Thm_GlobalTheory_CompanionTheory_Ar_Conj_pairHL_apply
import Theorems.hex_74.hex_df.Thm_GlobalTheory_CompanionTheory_Ar_Conj_pairH_inr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Conj
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv
variable {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O]
namespace GlobalTheory.CompanionTheory.Ar.Conj
theorem _root_.solution (B : FB R d O) : Function.Bijective (pairHL B) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro y hy
    have h : ∀ y', pairH B y y' = 0 := fun y' => by rw [← pairHL_apply, hy]; rfl
    have h1 : y.1 = 0 := by
      funext i
      simpa [pairH_inr] using h (0, Pi.single i 1)
    have h2 : y.2 = 0 := by
      funext i
      simpa [pairH, h1] using h (Pi.single i 1, 0)
    exact Prod.ext h1 h2
  · intro f
    let u : Fin d → R := fun i => f (0, Pi.single i 1)
    let φ : Fin d → R := fun i => u ⬝ᵥ (bil B.sy 1 1).mulVec (Pi.single i 1) - f (Pi.single i 1, 0)
    refine ⟨(u, φ), LinearMap.prod_ext ?_ ?_⟩
    · refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
      simp [pairHL_apply, pairH, φ]
    · refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
      simp [pairHL_apply, pairH, u]
end GlobalTheory.CompanionTheory.Ar.Conj
