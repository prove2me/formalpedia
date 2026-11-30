-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.resBridge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:21:28.024053+00:00
-- url     : https://prove2.me/submissions/377f8e7d-4d3f-4b20-84e8-eb9c5a9cc8b6

import Definitions.hex_0f.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeA
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Theorems.hex_ce.hex_36.Thm_ReciprocityTheory_ChartRestriction_G_Geo_brBad_null
import Theorems.hex_6d.hex_27.Thm_ReciprocityTheory_ChartRestriction_G_Geo_brFib_finite
import Theorems.hex_4f.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_Geo_brFibreSum_ae
import Theorems.hex_3f.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_brIntegrable
import Theorems.hex_43.hex_1e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_potOf_isPotential
import Theorems.hex_4b.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_pushForward_null


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
open MvPolynomial MeasureTheory ReciprocityTheory.AnForm.M
namespace ReciprocityTheory.ChartRestriction.G.Geo
theorem _root_.solution : ResBridgeStatement := by
  intro K _ ι _ P J e R Ψ L A s hP hΨ hL hA hs
  haveI := R.compact
  haveI := R.t2

  have key := pushForward_null R.A (fun j => potOf R (L j))
    (fun j => potOf_isPotential R (L j) (hL j)) (brQ R Ψ) (brBad R Ψ)
    (brBad_null R Ψ hP hΨ)
    (fun x hx j hj => by
      by_contra h
      apply hx
      simp only [brBad, Set.mem_union, Set.mem_setOf_eq]
      exact Or.inr ⟨j, hj, h⟩)
    (brFib_finite (R := R) (Ψ := Ψ) hP hΨ) _ (brIntegrable R L A s hP hL hA hs)
  rw [key]
  unfold ptsIntegralAt

  exact MeasureTheory.integral_congr_ae (brFibreSum_ae R Ψ L A s hP hΨ hL hA hs)
end ReciprocityTheory.ChartRestriction.G.Geo
