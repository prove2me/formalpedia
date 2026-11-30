-- Prove2me | solution 1 for GlobalTheory.FrameSign.val_iso_linComb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:10:21.855878+00:00
-- url     : https://prove2.me/submissions/46057d71-bab1-45bb-85bd-dd6758aa4cf9

import Mathlib
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_55.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_IsOrth
import Definitions.hex_78.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_TripleProductTorusPeriodicBounded
import Definitions.hex_62.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_AhFrameFactorEqNegOnePowRiemannForm
import Theorems.hex_26.hex_b3.Thm_GlobalTheory_CubeValues_val_linComb
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_68.hex_8e.Thm_GlobalTheory_PullHermitian_unitVal_iso
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_1b.hex_e5.Thm_P2M_GlobalTheory_PullHermitian_valAt__eq_unitVal_3711952a0e7e
import Theorems.hex_a7.hex_af.Thm_P2M_GlobalTheory_valAt__rules_bb0546efa0f1
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree GlobalTheory.EtaForm GlobalTheory.EtaAn GlobalTheory.ArcQ
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.FrameSign
open GlobalTheory.AppellHumbertTrivial GlobalTheory.FrameUnits GlobalTheory.CubeValues
namespace GlobalTheory.FrameSign
theorem _root_.solution {X : Scheme.{0}} (x : Sp ℂ ⟶ X) (L : LB X) {K : Type} [Fintype K] (φ : K → (X ⟶ X))
    (ε : K → ℤ) (w : LB.Iso L (L.LinComb φ ε)) (hw : w.IsGen) (J J' : K → L.ι) (j j' : L.ι)
    (hJ : ⊤ ≤ x ⁻¹ᵁ L.wchart φ J) (hJ' : ⊤ ≤ x ⁻¹ᵁ L.wchart φ J') (hj : ⊤ ≤ x ⁻¹ᵁ L.U j)
    (hj' : ⊤ ≤ x ⁻¹ᵁ L.U j') :
    valAt' x _ (w.s (J, j)).val =
      (valAt' x (L.U j ⊓ L.U j') (L.g j j').val ^ (-1 : ℤ) *
        ∏ k, valAt' (x ≫ φ k) (L.U (J k) ⊓ L.U (J' k)) (L.g (J k) (J' k)).val ^ ε k) *
        valAt' x _ (w.s (J', j')).val := by
  have h := congrArg Units.val (PullHermitian.unitVal_iso x w hw J J' j j' hJ hJ' hj hj')
  rw [Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val] at h
  simp only [← PullHermitian.valAt'_eq_unitVal] at h
  rw [← val_linComb x valAt'_rules L φ ε J J' hJ hJ', zpow_neg_one, mul_comm (_ ⁻¹),
    PullHermitian.valAt'_eq_unitVal x (U := ((L.LinComb φ ε).div L).U (J, j)) (PullHermitian.inf_of x hJ hj),
    PullHermitian.valAt'_eq_unitVal x (U := ((L.LinComb φ ε).div L).U (J', j')) (PullHermitian.inf_of x hJ' hj')]
  exact h
end GlobalTheory.FrameSign
