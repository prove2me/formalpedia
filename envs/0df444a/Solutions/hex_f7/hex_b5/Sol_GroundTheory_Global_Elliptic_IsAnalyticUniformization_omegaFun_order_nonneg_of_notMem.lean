-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.IsAnalyticUniformization.omegaFun_order_nonneg_of_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T11:58:29.242144+00:00
-- url     : https://prove2.me/submissions/73b99470-017f-4d27-994c-3f25adf10f6a

import Mathlib
import Definitions.hex_fc.hex_ad.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformization
import Definitions.hex_db.hex_c1.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformizationClassification
import Theorems.hex_a6.hex_dd.Thm_GroundTheory_Global_Elliptic_exists_eq_some_ptX_ptY
import Theorems.hex_ed.hex_12.Thm_GroundTheory_Global_Elliptic_IsAnalyticUniformization_analyticAt_ptX_ptY
import Theorems.hex_67.hex_8e.Thm_GroundTheory_Global_Elliptic_IsAnalyticUniformization_deriv_relation
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_e9.hex_bd.Thm_GroundTheory_Global_Elliptic_torusEquivPoint_mk
import Theorems.hex_c5.hex_0b.Thm_GroundTheory_Global_Elliptic_weierstrassCoeff_one
import Theorems.hex_39.hex_45.Thm_GroundTheory_Global_Elliptic_weierstrassCoeff_two
import Theorems.hex_39.hex_aa.Thm_GroundTheory_Global_Elliptic_weierstrassCoeff_zero
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_9b.hex_69.Thm_P2M_GroundTheory_Global_Elliptic_latticeOfTau____29e4a99442e2
import Theorems.hex_03.hex_77.Thm_P2M_GroundTheory_Global_Elliptic_latticeOfTau____cd64e51b6620
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply
attribute [local simp] GroundTheory.Global.Elliptic.torusEquivPoint_mk
attribute [local simp] GroundTheory.Global.Elliptic.weierstrassCoeff_one
attribute [local simp] GroundTheory.Global.Elliptic.weierstrassCoeff_two
attribute [local simp] GroundTheory.Global.Elliptic.weierstrassCoeff_zero
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] P2M_GroundTheory_Global_Elliptic_latticeOfTau____29e4a99442e2
attribute [local simp] P2M_GroundTheory_Global_Elliptic_latticeOfTau____cd64e51b6620



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Complex Filter Topology Set WeierstrassCurve GroundTheory.Arith.Abelian
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {L L' : PeriodPair} {g : ℂ →+ (weierstrassCurve L').toAffine.Point}
namespace GroundTheory.Global.Elliptic
namespace IsAnalyticUniformization
theorem _root_.solution
    (hg : IsAnalyticUniformization L.lattice g) {z : ℂ} (hz : z ∉ L.lattice) :
    0 ≤ meromorphicOrderAt (omegaFun g) z := by
  obtain ⟨hX, hY⟩ := hg.analyticAt_ptX_ptY hz
  by_cases hY0 : ptY (g z) = 0
  · obtain ⟨h, -⟩ := exists_eq_some_ptX_ptY (fun h0 ↦ hz ((hg.map_eq_zero_iff z).1 h0))
    have hD : 3 * ptX (g z) ^ 2 + (weierstrassCurve L').a₄ ≠ 0 := by
      have h' := ((Affine.nonsingular_iff' _ _).1 h).2
      simp only [weierstrassCurve_a₁, weierstrassCurve_a₂, weierstrassCurve_a₃, hY0, zero_mul,
        mul_zero, add_zero, zero_sub, ne_eq, neg_eq_zero, not_true_eq_false, or_false] at h'
      exact h'
    set T : ℂ → ℂ := fun w ↦ deriv (fun v ↦ ptY (g v)) w /
      (3 * ptX (g w) ^ 2 + (weierstrassCurve L').a₄)
    have hT : AnalyticAt ℂ T z := hY.deriv.div (by fun_prop) hD
    have hDev : ∀ᶠ w in 𝓝 z, 3 * ptX (g w) ^ 2 + (weierstrassCurve L').a₄ ≠ 0 :=
      ((continuousAt_const.mul (hX.continuousAt.pow 2)).add continuousAt_const).eventually_ne hD
    have key : omegaFun g =ᶠ[𝓝[≠] z] T := by
      rcases hY.eventually_eq_zero_or_eventually_ne_zero with h0 | hne
      · have hd : ∀ᶠ w in 𝓝 z, deriv (fun v ↦ ptY (g v)) w = 0 := by
          filter_upwards [h0.eventually_nhds] with w hw
          have hw' : (fun v ↦ ptY (g v)) =ᶠ[𝓝 w] fun _ ↦ (0 : ℂ) := hw
          rw [hw'.deriv_eq]
          exact deriv_const w 0
        filter_upwards [nhdsWithin_le_nhds h0, nhdsWithin_le_nhds hd] with w hw hdw
        simp only [omegaFun, T, hw, hdw, mul_zero, div_zero, zero_div]
      · filter_upwards [hne, nhdsWithin_le_nhds (hg.deriv_relation hz), nhdsWithin_le_nhds hDev]
          with w hw hrel hDw
        simp only [omegaFun, T]
        rw [div_eq_div_iff (mul_ne_zero two_ne_zero hw) hDw]
        linear_combination -hrel
    rw [meromorphicOrderAt_congr key]
    exact hT.meromorphicOrderAt_nonneg
  · exact (hX.deriv.div (analyticAt_const.mul hY) (mul_ne_zero two_ne_zero hY0)).meromorphicOrderAt_nonneg
end IsAnalyticUniformization
end GroundTheory.Global.Elliptic
