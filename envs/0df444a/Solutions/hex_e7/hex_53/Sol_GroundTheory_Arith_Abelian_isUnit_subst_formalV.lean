-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.isUnit_subst_formalV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:14:10.024954+00:00
-- url     : https://prove2.me/submissions/3b95a36f-fe61-49e3-ab03-e5f39bd42479

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
import Theorems.hex_d0.hex_dc.Thm_GroundTheory_Arith_Abelian_constantCoeff_formalV

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open PowerSeries
noncomputable section
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {τ : Type*} {u : MvPowerSeries τ R}
    (hu : MvPowerSeries.constantCoeff u = 0) : IsUnit (PowerSeries.subst u (formalV W)) := by
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero hu
  have h1 : IsUnit (formalV W) := by
    refine MvPowerSeries.isUnit_iff_constantCoeff.2 ?_
    rw [show MvPowerSeries.constantCoeff (formalV W) = 1 from constantCoeff_formalV W]
    exact isUnit_one
  rw [← PowerSeries.coe_substAlgHom hs]
  exact h1.map _
end GroundTheory.Arith.Abelian
