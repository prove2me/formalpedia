-- Prove2me | solution 1 for GlobalTheory.ZH.TwSec.isProd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:20:46.161367+00:00
-- url     : https://prove2.me/submissions/18ec5fd5-3a8c-48c8-851e-de62c1fda2d2

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_d2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPartPartSec
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_fc.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PureWeightSectionToTwistedPolarisationPower
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_f7.hex_b6.Thm_GlobalTheory_ZH_TwSec_cob_self
import Theorems.hex_12.hex_fb.Thm_GlobalTheory_ZH_TwSec_cb_basis
import Theorems.hex_63.hex_60.Thm_GlobalTheory_ZH_TwSec_IsProd_add
import Theorems.hex_9c.hex_e8.Thm_GlobalTheory_ZH_TwSec_IsProd_sub
import Theorems.hex_fb.hex_e4.Thm_GlobalTheory_ZH_TwSec_isProd_zero
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TwSec
variable {S Z : Scheme.{0}} (E : SplitExt S)
variable {E}
variable (E)
namespace GlobalTheory.ZH.TwSec
theorem _root_.solution (χ : E.X) : IsProd E χ := by
  let H : AddSubgroup E.X :=
    { carrier := {χ | IsProd E χ}
      add_mem' := IsProd.add
      zero_mem' := isProd_zero E
      neg_mem' := fun {χ} h => IsProd.sub h (by rw [add_neg_cancel]; exact isProd_zero E) }
  rw [← E.basis.sum_repr χ]
  refine H.sum_mem fun k _ => H.zsmul_mem ?_ _
  exact ((cob_self (E.O (E.basis k)).isLB).refine (fun p : _ × E.ChartIdx => (p.1, p.2 k))
    fun p => inf_le_inf_left _ (E.chart_le _ _)).congr fun y p q _ _ => by rw [cb_basis]
end GlobalTheory.ZH.TwSec
