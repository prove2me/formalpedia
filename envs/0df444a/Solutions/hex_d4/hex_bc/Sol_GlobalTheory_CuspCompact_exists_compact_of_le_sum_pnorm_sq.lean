-- Prove2me | solution 1 for GlobalTheory.CuspCompact.exists_compact_of_le_sum_pnorm_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:17:21.216153+00:00
-- url     : https://prove2.me/submissions/a0b9e73e-7731-405b-b5ae-77db85e868c4

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_0e.hex_93.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalDecayHolds
import Definitions.hex_56.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_RealFlowPeriodsSpanEqTop
import Definitions.hex_c5.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsCompactOfLeSumPnormSq
import Theorems.hex_0b.hex_2f.Thm_GlobalTheory_CuspCompact_exists_sum_exp_lt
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
import Theorems.hex_ae.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_cuspidalDecay_holds
import Theorems.hex_ca.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_FD_spectralGap_holds
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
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
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory
open GlobalTheory.CuspCompact
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.CuspCompact
theorem _root_.solution :
    LineBundleFirstBoundGlobalGeneration (E := E) → MahlerCompactnessCriterion (E := E) →
    ∀ (r : ℕ) (X : Data E r) (Xa : ArchInM X) (c0 : ℝ), 0 < c0 →
    ∃ C : Set (Frame X.Ψ r), IsCompact C ∧ C ⊆ X.dom ∧ ∀ x ∈ X.dom,
      c0 ≤ ∑ k, X.pnorm Xa.L (Xa.w k) x ^ 2 →
        ∃ γ ∈ X.Γ, ∃ b ∈ Bor X.Ψ r, lact γ (rmul x b) ∈ C := by
  intro hLa hM2 r X Xa c0 h0
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine ⟨X.dom, Set.subsingleton_of_subsingleton.isCompact, subset_rfl, fun x hx _ => ?_⟩
    refine ⟨1, X.Γ.one_mem, x, fun τ => ⟨by simp, fun a => a.elim0⟩, ?_⟩
    rwa [Subsingleton.elim (lact 1 (rmul x x)) x]
  have hpos := (hLa r X hr).2.2
  choose c hc hcw using fun k => spectralGap_holds r X Xa.L (Xa.w k) (Xa.w_van k).1
  choose C hC using fun k => cuspidalDecay_holds r X Xa.L (Xa.w k) (c k) (hc k).le (hcw k)
  obtain ⟨δ, hδ, hlt⟩ := exists_sum_exp_lt C c hc c0 h0
  obtain ⟨K, hK, hKd, hKx⟩ := hM2 r X (Real.sqrt δ) (Real.sqrt_pos.2 hδ)
  refine ⟨K, hK, hKd, fun x hx hle => hKx x hx ?_⟩
  have hs : 0 < X.firstMinimumSq x := Real.sqrt_pos.1 (hpos x hx)
  refine Real.sqrt_le_sqrt (not_lt.1 fun h => ?_)
  have h1 := hlt _ hs h
  have h2 : ∑ k, X.pnorm Xa.L (Xa.w k) x ^ 2 ≤
      ∑ k, C k * Real.exp (-2 * Real.pi * c k / X.firstMinimumSq x) :=
    Finset.sum_le_sum fun k _ => hC k x hx
  linarith
end GlobalTheory.CuspCompact
