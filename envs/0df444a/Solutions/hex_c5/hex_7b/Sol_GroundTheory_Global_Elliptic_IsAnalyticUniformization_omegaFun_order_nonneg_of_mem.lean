-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.IsAnalyticUniformization.omegaFun_order_nonneg_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:31:45.820923+00:00
-- url     : https://prove2.me/submissions/d235bc8e-8601-46ad-a896-9306f8ccf275

import Mathlib
import Definitions.hex_fc.hex_ad.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformization
import Definitions.hex_db.hex_c1.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformizationClassification
import Theorems.hex_74.hex_fa.Thm_GroundTheory_Global_Elliptic_IsAnalyticUniformization_exists_chart
import Theorems.hex_8b.hex_99.Thm_GroundTheory_Global_Elliptic_IsAnalyticUniformization_meromorphic_ptX
import Theorems.hex_ca.hex_9c.Thm_GroundTheory_Global_Elliptic_IsAnalyticUniformization_meromorphic_ptY
import Theorems.hex_84.hex_82.Thm_GroundTheory_Global_Elliptic_IsAnalyticUniformization_equation_ptX_ptY
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_17.hex_99.Thm_GroundTheory_Global_Elliptic_IsPeriodic_meromorphicOrderAt_add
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
    (hg : IsAnalyticUniformization L.lattice g) {z : ℂ} (hz : z ∈ L.lattice) :
    0 ≤ meromorphicOrderAt (omegaFun g) z := by
  obtain ⟨U, V, hU, hV, hU0, hV0, hev⟩ := hg.exists_chart hz
  set X : ℂ → ℂ := fun w ↦ ptX (g w) with hXdef
  set Y : ℂ → ℂ := fun w ↦ ptY (g w) with hYdef
  set a₄ := (weierstrassCurve L').a₄
  set a₆ := (weierstrassCurve L').a₆
  have hXm : MeromorphicAt X z := hg.meromorphic_ptX z
  have hYm : MeromorphicAt Y z := hg.meromorphic_ptY z

  have hVne : ∀ᶠ w in 𝓝[≠] z, V w ≠ 0 := hev.mono fun _ h ↦ h.1
  have oVtop : meromorphicOrderAt V z ≠ ⊤ :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hV.meromorphicAt).2 hVne
  have oVpos : 0 < meromorphicOrderAt V z := by
    rw [← tendsto_zero_iff_meromorphicOrderAt_pos hV.meromorphicAt]
    have := hV.continuousAt.tendsto
    rw [hV0] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 oVtop
  have kpos : 0 < k := by
    rw [← hk] at oVpos
    exact_mod_cast oVpos

  have oY : meromorphicOrderAt Y z = ((-k : ℤ) : WithTop ℤ) := by
    have e : Y =ᶠ[𝓝[≠] z] V⁻¹ := by
      filter_upwards [hev] with w hw
      rw [Pi.inv_apply, ← one_div]
      exact hw.2.2
    rw [meromorphicOrderAt_congr e, meromorphicOrderAt_inv, ← hk]
    norm_cast

  have hgne : ∀ᶠ w in 𝓝[≠] z, w ∉ L.lattice := by
    filter_upwards [hev] with w hw hwL
    have h0 := (hg.map_eq_zero_iff w).2 hwL
    have h1 : ptY (g w) = 0 := by rw [h0]; rfl
    rw [hw.2.2] at h1
    exact one_div_ne_zero hw.1 h1
  have heq : (fun w ↦ Y w ^ 2) =ᶠ[𝓝[≠] z] fun w ↦ X w ^ 3 + a₄ * X w + a₆ := by
    filter_upwards [hgne] with w hw
    exact hg.equation_ptX_ptY hw
  have oY2 : meromorphicOrderAt (fun w ↦ Y w ^ 2) z = ((-(2 * k) : ℤ) : WithTop ℤ) := by
    show meromorphicOrderAt (Y ^ 2) z = _
    have e2 : ((2 : ℕ) : WithTop ℤ) = ((2 : ℤ) : WithTop ℤ) := by norm_cast
    rw [meromorphicOrderAt_pow hYm, oY, e2, ← WithTop.coe_mul]
    congr 1
    ring

  have hXneg : meromorphicOrderAt X z < 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨G, hG, hXG⟩ := hXm.meromorphicOrderAt_nonneg_iff.1 hcon
    have e2 : (fun w ↦ Y w ^ 2) =ᶠ[𝓝[≠] z] fun w ↦ G w ^ 3 + a₄ * G w + a₆ := by
      filter_upwards [heq, hXG] with w h1 h2
      rw [h1, h2]
    have h2 : 0 ≤ meromorphicOrderAt (fun w ↦ Y w ^ 2) z := by
      rw [meromorphicOrderAt_congr e2]
      exact (by fun_prop : AnalyticAt ℂ (fun w ↦ G w ^ 3 + a₄ * G w + a₆) z).meromorphicOrderAt_nonneg
    rw [oY2] at h2
    have : (0 : ℤ) ≤ -(2 * k) := by exact_mod_cast h2
    omega
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hXneg)
  have mneg : m < 0 := by
    rw [← hm] at hXneg
    exact_mod_cast hXneg

  have h1 : (m : WithTop ℤ) ≤ meromorphicOrderAt (fun w ↦ a₄ * X w) z := by
    show (m : WithTop ℤ) ≤ meromorphicOrderAt ((fun _ ↦ a₄) * X) z
    rw [meromorphicOrderAt_mul (MeromorphicAt.const a₄ z) hXm, ← hm]
    have := (analyticAt_const (v := a₄) (x := z)).meromorphicOrderAt_nonneg
    calc (m : WithTop ℤ) = 0 + m := (zero_add _).symm
      _ ≤ _ := add_le_add this le_rfl
  have h2 : (m : WithTop ℤ) ≤ meromorphicOrderAt (fun _ ↦ a₆) z :=
    le_trans (by exact_mod_cast mneg.le) analyticAt_const.meromorphicOrderAt_nonneg
  have hH : MeromorphicAt (fun w ↦ a₄ * X w + a₆) z := by fun_prop
  have h3 : (m : WithTop ℤ) ≤ meromorphicOrderAt (fun w ↦ a₄ * X w + a₆) z := by
    show (m : WithTop ℤ) ≤ meromorphicOrderAt ((fun w ↦ a₄ * X w) + fun _ ↦ a₆) z
    exact le_trans (le_min h1 h2) (meromorphicOrderAt_add (by fun_prop) (MeromorphicAt.const _ _))
  have oX3 : meromorphicOrderAt (fun w ↦ X w ^ 3) z = ((3 * m : ℤ) : WithTop ℤ) := by
    show meromorphicOrderAt (X ^ 3) z = _
    rw [meromorphicOrderAt_pow hXm, ← hm]
    norm_cast
  have oRHS : meromorphicOrderAt (fun w ↦ X w ^ 3 + a₄ * X w + a₆) z = ((3 * m : ℤ) : WithTop ℤ) := by
    have e : (fun w ↦ X w ^ 3 + a₄ * X w + a₆) = (fun w ↦ X w ^ 3) + fun w ↦ a₄ * X w + a₆ := by
      funext w; simp only [Pi.add_apply]; ring
    have hlt : meromorphicOrderAt (fun w ↦ X w ^ 3) z < meromorphicOrderAt (fun w ↦ a₄ * X w + a₆) z := by
      rw [oX3]
      exact lt_of_lt_of_le (by exact_mod_cast (by omega : 3 * m < m)) h3
    rw [e, meromorphicOrderAt_add_eq_left_of_lt hH hlt, oX3]
  have hkm : 3 * m = -(2 * k) := by
    have := (meromorphicOrderAt_congr heq).symm.trans oY2
    rw [oRHS] at this
    exact_mod_cast this

  have oX' : meromorphicOrderAt (deriv X) z = ((m - 1 : ℤ) : WithTop ℤ) :=
    meromorphicOrderAt_deriv_eq_sub_one (by exact_mod_cast mneg.ne) hm.symm
  have o2Y : meromorphicOrderAt (fun w ↦ 2 * Y w) z = ((-k : ℤ) : WithTop ℤ) := by
    show meromorphicOrderAt ((fun _ ↦ (2 : ℂ)) * Y) z = _
    rw [meromorphicOrderAt_mul_of_ne_zero analyticAt_const two_ne_zero, oY]
  have e : omegaFun g = deriv X * (fun w ↦ 2 * Y w)⁻¹ := by
    funext w
    simp only [omegaFun, Pi.mul_apply, Pi.inv_apply, div_eq_mul_inv]
    rfl
  rw [e, meromorphicOrderAt_mul hXm.deriv (show MeromorphicAt (fun w ↦ 2 * Y w) z by fun_prop).inv,
    meromorphicOrderAt_inv, oX', o2Y]
  have : (0 : ℤ) ≤ m - 1 + k := by omega
  have e' : (((m - 1 : ℤ) : WithTop ℤ) + -((-k : ℤ) : WithTop ℤ)) = ((m - 1 + k : ℤ) : WithTop ℤ) := by
    norm_cast
    ring
  rw [e']
  exact_mod_cast this
end IsAnalyticUniformization
end GroundTheory.Global.Elliptic
