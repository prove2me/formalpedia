-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.BigB.Hf_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:11:54.297783+00:00
-- url     : https://prove2.me/submissions/e660c2ed-46b0-4ba1-ba05-3e5fc1a89361

import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_88.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ModeHalfStatementPfC
import Definitions.hex_eb.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPfB
import Definitions.hex_f7.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_PointwiseNormInvarianceHolds
import Definitions.hex_ee.hex_df.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ModelNefness
import Definitions.hex_7d.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_BoundedSectionAlgebra
import Definitions.hex_80.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_BigStatementPfB
import Theorems.hex_32.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_BigB_S_pos
import Theorems.hex_6e.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_BigB_lam_ne
import Theorems.hex_3e.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ModeHalfC_first_minimum_pos
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_9d.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantFamilyNorms_c_pos
import Theorems.hex_1b.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_FD_QuadraticLatticeForms_c_pos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up
open ReciprocityTheory.ChartRestriction.G.AR.Up.BigB
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.BigB
theorem _root_.solution (X : Data E r) (Xa : ArchInM X) {h1 : ℝ} (hh1 : 0 < h1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ X.dom, X.la1 x < ε → Hf X Xa x < h1 := by
  obtain ⟨K4, hK4⟩ := Xa.p4
  obtain ⟨K3, hK3⟩ := Xa.p3
  obtain ⟨ca, ε0, hca, hε0, hp1⟩ := Xa.p1
  obtain ⟨g2, hg2⟩ := Xa.genus_even
  have hg0 : Xa.g0 = 2 * g2 := by omega
  have hg2p : 1 ≤ g2 := by have := Xa.genus_pos; omega
  have hdiv : Xa.g0 / 2 = g2 := by omega
  set k0 : ℝ := ((Xa.i * (Xa.g0 / 2) : ℕ) : ℝ) with hk0
  have hi : (1 : ℝ) ≤ Xa.i := by exact_mod_cast Xa.i_pos
  have hg2r : (1 : ℝ) ≤ g2 := by exact_mod_cast hg2p
  have hg : (2 : ℝ) ≤ Xa.g0 := by rw [hg0]; push_cast; linarith
  have hk0e : k0 = Xa.i * ((Xa.g0 : ℝ) / 2) := by rw [hk0, hdiv, hg0]; push_cast; ring
  have hk0p : 0 < k0 := by rw [hk0e]; positivity
  have hc := Xa.c_pos
  have hT : (44 : ℝ) ≤ Xa.T := by
    have h1 := Xa.T_ge
    have h2 := Xa.n_ge
    have : 44 ≤ Xa.T := by nlinarith
    exact_mod_cast this
  have hcg : Xa.c * Xa.g0 < 1 := by
    have := Xa.Tcg0
    nlinarith
  have hcl : Xa.c < 1 / (Xa.g0 : ℝ) := by rw [lt_div_iff₀ (by linarith)]; linarith
  set β : ℝ := 4 * (1 / (Xa.g0 : ℝ) - Xa.c) * ca with hβ
  have hβ0 : 0 < β := by
    have : 0 < 1 / (Xa.g0 : ℝ) - Xa.c := by linarith
    positivity
  set K : ℝ := max ((max K4 0) ^ (1 / k0) * (max K3 0) ^ 2) 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  set M : ℝ := max (Real.log (K / h1)) 0 + 1 with hM
  have hM0 : 0 < M := by positivity
  refine ⟨min ε0 (Real.sqrt (β / M)), lt_min hε0 (Real.sqrt_pos.mpr (by positivity)), fun x hx hl => ?_⟩
  have hlpos : 0 < X.la1 x := ModeHalfC.first_minimum_pos X hx (lam_ne X Xa)
  have hl0 : X.la1 x < ε0 := lt_of_lt_of_le hl (min_le_left _ _)
  have hl1 : X.la1 x < Real.sqrt (β / M) := lt_of_lt_of_le hl (min_le_right _ _)
  have hph : ca / X.la1 x ^ 2 ≤ Xa.ph x := hp1 x hx hl0
  have hS := S_pos X Xa hx
  have hA : (X.pnorm ((Xa.i * (Xa.g0 / 2)) • Xa.de) Xa.et x ^ 2) ^ (1 / k0) ≤
      (max K4 0) ^ (1 / k0) * Real.exp (-(4 / (Xa.g0 : ℝ)) * Xa.ph x) := by
    have h1 := (hK4 x hx).trans (mul_le_mul_of_nonneg_right (le_max_left K4 0) (Real.exp_pos _).le)
    have h2 := Real.rpow_le_rpow (sq_nonneg _) h1 (by positivity : (0 : ℝ) ≤ 1 / k0)
    rw [Real.mul_rpow (le_max_right _ _) (Real.exp_pos _).le, ← Real.exp_mul] at h2
    convert h2 using 3
    rw [hk0e]; field_simp; ring
  have hS' : Real.exp (-(2 * Xa.c * Xa.ph x)) ≤ max K3 0 * ∑ k, X.pnorm Xa.L (Xa.w k) x ^ 2 :=
    (hK3 x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hS.le)
  have hK3p : 0 < max K3 0 := by
    by_contra h0
    have : max K3 0 = 0 := le_antisymm (not_lt.mp h0) (le_max_right _ _)
    rw [this, zero_mul] at hS'
    exact absurd hS' (not_le.mpr (Real.exp_pos _))
  have hS2 : Real.exp (-(4 * Xa.c * Xa.ph x)) ≤ (max K3 0) ^ 2 * (∑ k, X.pnorm Xa.L (Xa.w k) x ^ 2) ^ 2 := by
    have e : Real.exp (-(4 * Xa.c * Xa.ph x)) = Real.exp (-(2 * Xa.c * Xa.ph x)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [e, ← mul_pow]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hS' 2
  have hexp : Real.exp (-(4 / (Xa.g0 : ℝ)) * Xa.ph x) ≤
      Real.exp (-(β / X.la1 x ^ 2)) * Real.exp (-(4 * Xa.c * Xa.ph x)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h4 : β / X.la1 x ^ 2 = 4 * (1 / (Xa.g0 : ℝ) - Xa.c) * (ca / X.la1 x ^ 2) := by
      rw [hβ]; ring
    rw [h4]
    have h6 := mul_le_mul_of_nonneg_left hph (by
      have : 0 ≤ 1 / (Xa.g0 : ℝ) - Xa.c := by linarith
      positivity : (0 : ℝ) ≤ 4 * (1 / (Xa.g0 : ℝ) - Xa.c))
    have h7 : -(4 / (Xa.g0 : ℝ)) * Xa.ph x = -(4 * (1 / (Xa.g0 : ℝ) - Xa.c)) * Xa.ph x - 4 * Xa.c * Xa.ph x := by
      ring
    rw [h7]; linarith
  have hH : Hf X Xa x ≤ K * Real.exp (-(β / X.la1 x ^ 2)) := by
    unfold Hf
    have hS2p : 0 < (∑ k, X.pnorm Xa.L (Xa.w k) x ^ 2) ^ 2 := by positivity
    rw [div_le_iff₀ hS2p]
    calc (X.pnorm ((Xa.i * (Xa.g0 / 2)) • Xa.de) Xa.et x ^ 2) ^ (1 / k0)
        ≤ (max K4 0) ^ (1 / k0) * Real.exp (-(4 / (Xa.g0 : ℝ)) * Xa.ph x) := hA
      _ ≤ (max K4 0) ^ (1 / k0) * (Real.exp (-(β / X.la1 x ^ 2)) *
            ((max K3 0) ^ 2 * (∑ k, X.pnorm Xa.L (Xa.w k) x ^ 2) ^ 2)) := by
          gcongr
          exact hexp.trans (mul_le_mul_of_nonneg_left hS2 (Real.exp_pos _).le)
      _ = ((max K4 0) ^ (1 / k0) * (max K3 0) ^ 2) * Real.exp (-(β / X.la1 x ^ 2)) *
            (∑ k, X.pnorm Xa.L (Xa.w k) x ^ 2) ^ 2 := by ring
      _ ≤ K * Real.exp (-(β / X.la1 x ^ 2)) * (∑ k, X.pnorm Xa.L (Xa.w k) x ^ 2) ^ 2 := by
          gcongr
          exact le_max_left _ _
  have hl2 : X.la1 x ^ 2 < β / M := by
    have := Real.sq_sqrt (show 0 ≤ β / M by positivity)
    nlinarith [Real.sqrt_nonneg (β / M)]
  have hbig : M < β / X.la1 x ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    rw [lt_div_iff₀ hM0] at hl2
    linarith
  have hlog : Real.log (K / h1) < β / X.la1 x ^ 2 := by
    have : Real.log (K / h1) ≤ M - 1 := by rw [hM]; simp
    linarith
  have hfin : K * Real.exp (-(β / X.la1 x ^ 2)) < h1 := by
    have h1' : Real.exp (-(β / X.la1 x ^ 2)) < h1 / K := by
      rw [show h1 / K = Real.exp (-Real.log (K / h1)) by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]]
      exact Real.exp_lt_exp.mpr (by linarith)
    rw [lt_div_iff₀ (by linarith)] at h1'
    linarith
  linarith
end ReciprocityTheory.ChartRestriction.G.AR.Up.BigB
