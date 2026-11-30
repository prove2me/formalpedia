-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.mem_basicOpen_iff_val_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:48:25.539709+00:00
-- url     : https://prove2.me/submissions/714dbb59-cbee-48b6-b3de-814417a53415

import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Definitions.hex_01.hex_44.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_BijOnClosedPointsOfIsIso
import Definitions.hex_e5.hex_6c.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsBasicOpenCover
import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsClosedOfChartIdeal
import Theorems.hex_7a.hex_66.Thm_ReciprocityTheory_AnForm_R_val_eq_zero_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open MvPolynomial AlgebraicGeometry CategoryTheory
noncomputable section
namespace ReciprocityTheory.AnForm.R
theorem _root_.solution {S : Scheme.{0}} (s : S ⟶ Spec (.of ℂ)) [LocallyOfFiniteType s]
    {U : S.Opens} (f : Γ(S, U)) (x : S) (hx : x ∈ U) (hc : IsClosed ({x} : Set S)) :
    x ∈ S.basicOpen f ↔ val s f x hx ≠ 0 := by
  rw [Ne, val_eq_zero_iff s f x hx hc, Scheme.evaluation_eq_zero_iff_notMem_basicOpen, not_not]
end ReciprocityTheory.AnForm.R
