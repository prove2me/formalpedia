-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.FD.spectralGap_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:42:24.695799+00:00
-- url     : https://prove2.me/submissions/fa0f3cae-c75e-407e-898e-4e06312156b2

import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_47.hex_a4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ModerateCoefficientPositivityHolds
import Definitions.hex_34.hex_ce.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IntegerApproximationCountHolds
import Definitions.hex_1a.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_HermitianTraceFormVanishing
import Definitions.hex_56.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_RealFlowPeriodsSpanEqTop
import Theorems.hex_b2.hex_f2.Thm_ReciprocityTheory_ChartRestriction_G_FD_realFlowPeriods_span_eq_top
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
import Theorems.hex_3e.hex_13.Thm_ReciprocityTheory_ChartRestriction_G_FD_moderateCoefficientPositivity_holds
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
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
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open NumberField Complex Module
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E]
namespace ReciprocityTheory.ChartRestriction.G.FD
theorem _root_.solution : CuspFormGapCondition (E := E) := by
  classical
  unfold CuspFormGapCondition
  intro r X la P hP
  have hP' : X.IsBddSec la P ∧ ∀ ξ, X.IsIso ξ → ∀ x ∈ X.dom, X.fj la ξ 0 P x = 0 := hP
  have hB : X.IsSec la P ∧ ∃ C : ℝ, ∀ x ∈ X.dom, X.pnorm la P x ≤ C := hP'.1
  obtain ⟨C, hC⟩ := hB.2
  have hm3 := moderateCoefficientPositivity_holds (E := E)
  unfold ModerateCoefficientPositivity at hm3
  have hnn := (hm3 r X la P C 0 hB.1 (fun x hx => by simpa using hC x hx)).1
  have hspan := realFlowPeriods_span_eq_top X la
  obtain ⟨T, hTS, hTspan, hTli⟩ := exists_linearIndependent ℝ
    {p : X.Ψ → ℝ | ∃ a : E, cc a = a ∧ IsIntegral ℤ a ∧
      p = fun τ => ((X.m * X.chiOrd la : ℕ) : ℝ) * (τ.1 a).re}
  rw [hspan] at hTspan
  have hTfin : T.Finite := hTli.setFinite
  set M : ℝ := ∑ p ∈ hTfin.toFinset, ∑ σ, |p σ| with hM
  have hM0 : 0 ≤ M :=
    Finset.sum_nonneg (fun p _ => Finset.sum_nonneg (fun σ _ => abs_nonneg (p σ)))
  have hcpos : (0 : ℝ) < 1 / (2 * M + 2) := div_pos one_pos (by linarith)
  refine ⟨1 / (2 * M + 2), hcpos, ?_⟩
  show P ∈ X.SS la ∧ ∀ ξ, X.IsIso ξ → ∀ ν : X.Ψ → ℝ, ∑ τ, ν τ ≤ 1 / (2 * M + 2) →
    ∀ x ∈ X.dom, X.fj la ξ ν P x = 0
  refine ⟨hP, ?_⟩
  intro ξ hξ ν hν x hx
  by_contra hne
  have hint : ∀ p ∈ X.periods la, ∃ k : ℤ, 2 * ∑ τ, ν τ * p τ = k := by
    by_contra hc
    apply hne
    rw [Data.fj, if_neg hc]
  have hpos : ∀ τ, 0 ≤ ν τ := hnn ξ hξ ν x hx hne
  have hsmall : ∀ τ, ν τ ≤ 1 / (2 * M + 2) := fun τ =>
    le_trans (Finset.single_le_sum (fun σ _ => hpos σ) (Finset.mem_univ τ)) hν
  have hzero : ∀ p ∈ T, ∑ σ, ν σ * p σ = 0 := by
    intro p hp
    obtain ⟨k, hk⟩ := hint p (AddSubgroup.subset_closure (hTS hp))
    have hpM : ∑ σ, |p σ| ≤ M :=
      Finset.single_le_sum (f := fun q : X.Ψ → ℝ => ∑ σ, |q σ|)
        (fun q _ => Finset.sum_nonneg (fun σ _ => abs_nonneg (q σ))) (hTfin.mem_toFinset.2 hp)
    have habs : |∑ σ, ν σ * p σ| ≤ 1 / (2 * M + 2) * M := by
      calc |∑ σ, ν σ * p σ| ≤ ∑ σ, |ν σ * p σ| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ σ, 1 / (2 * M + 2) * |p σ| := by
          apply Finset.sum_le_sum
          intro σ _
          rw [abs_mul, abs_of_nonneg (hpos σ)]
          exact mul_le_mul_of_nonneg_right (hsmall σ) (abs_nonneg _)
        _ = 1 / (2 * M + 2) * ∑ σ, |p σ| := by simp only [Finset.mul_sum]
        _ ≤ 1 / (2 * M + 2) * M := mul_le_mul_of_nonneg_left hpM hcpos.le
    have hfrac : 2 * (1 / (2 * M + 2) * M) < 1 := by
      rw [show 2 * (1 / (2 * M + 2) * M) = (2 * M) / (2 * M + 2) by ring,
        div_lt_one (by linarith)]
      linarith
    have hlt : |(k : ℝ)| < 1 := by
      rw [← hk, abs_mul, abs_two]
      linarith
    have hk0 : k = 0 := by
      have h := abs_lt.1 hlt
      have h1 : -1 < k := by exact_mod_cast h.1
      have h2 : k < 1 := by exact_mod_cast h.2
      omega
    rw [hk0, Int.cast_zero] at hk
    linarith
  let f : (X.Ψ → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun q => ∑ σ, ν σ * q σ
      map_add' := fun q q' => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c q => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun σ _ => by ring) }
  have hle : Submodule.span ℝ T ≤ LinearMap.ker f := by
    rw [Submodule.span_le]
    intro p hp
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    exact hzero p hp
  have hmem : ν ∈ Submodule.span ℝ T := by
    rw [hTspan]
    exact Submodule.mem_top
  have hsq : ∑ σ, ν σ * ν σ = 0 := LinearMap.mem_ker.1 (hle hmem)
  have hν0 : ν = 0 := by
    funext σ
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (ν i))).1 hsq σ
      (Finset.mem_univ σ)
    simpa using mul_self_eq_zero.1 h
  subst hν0
  exact hne (hP'.2 ξ hξ x hx)
end ReciprocityTheory.ChartRestriction.G.FD
