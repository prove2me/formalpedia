-- Prove2me | solution 1 for GlobalTheory.FlatPoints.exists_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T04:37:43.293484+00:00
-- url     : https://prove2.me/submissions/d6d9cdd8-bd5d-40c5-8806-bedd41fbedaa

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_d6.hex_eb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfE
import Definitions.hex_c5.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsCompactOfLeSumPnormSq
import Definitions.hex_ee.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_EventuallySplit
import Definitions.hex_fe.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_SumNormSqOrbit
import Theorems.hex_2b.hex_73.Thm_GlobalTheory_FlatPoints_norm_comb_sq_le
import Theorems.hex_70.hex_a5.Thm_GlobalTheory_FlatPoints_pnorm_sq_eq
import Theorems.hex_20.hex_23.Thm_GlobalTheory_FlatPoints_sum_pnorm_sq_eq
import Theorems.hex_5c.hex_54.Thm_GlobalTheory_FlatPoints_comb_mem
import Theorems.hex_81.hex_8a.Thm_GlobalTheory_FlatPoints_sum_norm_sq_orbit
import Theorems.hex_d4.hex_bc.Thm_GlobalTheory_CuspCompact_exists_compact_of_le_sum_pnorm_sq
import Theorems.hex_f1.hex_ba.Thm_GlobalTheory_FiniteZeroOrbits_finite_orbits
import Theorems.hex_9c.hex_4d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoE_bchar_ne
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
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm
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
open GlobalTheory GlobalTheory.FlatPoints
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.FlatPoints
theorem _root_.solution : LineBundleFirstBoundGlobalGeneration (E := E) → MahlerCompactnessCriterion (E := E) → ∀ (r : ℕ) (X : Data E r) (Xa : ArchInM X) (t : Fin (nd X + 1) → Fin Xa.N → ℂ),
    let sf : Fin (nd X + 1) → Frame X.Ψ r → ℂ := fun i x => ∑ j, t i j * Xa.w j x
    (∃ K : ℝ, ∀ x ∈ X.dom, ∑ k, ‖Xa.w k x‖ ^ 2 ≤ K * ∑ i, ‖sf i x‖ ^ 2) →
    (∃ ε c0 : ℝ, 0 < ε ∧ 0 < c0 ∧ ∀ x ∈ X.dom, ∑ i : Fin (nd X), ‖sf i.succ x‖ ^ 2 < ε * ‖sf 0 x‖ ^ 2 →
      c0 ≤ ∑ k, X.pnorm Xa.L (Xa.w k) x ^ 2) →
    (∀ x ∈ X.dom, (∀ k : Fin (nd X), sf k.succ x = 0) → (fderiv ℂ (fun z : V (nd X) => (WithLp.toLp 2 fun k =>
      sf k.succ (cpt X x z) / sf 0 (cpt X x z) : V (nd X))) 0).det ≠ 0) →
    ∃ Fl : FlatM X Xa, Fl.w0 = sf 0 ∧ Fl.s = fun k => sf k.succ := by
  intro hLa hM2 r X Xa t sf ⟨K, hK⟩ ⟨ε, c0, hε, hc0, hsm⟩ hdet
  have hvan : ∀ i, sf i ∈ X.SSgt Xa.L 0 := fun i => comb_mem X _ 0 (t i) Xa.w Xa.w_van
  have hsec : ∀ i, X.IsSec Xa.L (sf i) := fun i => (hvan i).1.1.1
  have hwsec : ∀ k, X.IsSec Xa.L (Xa.w k) := fun k => (Xa.w_van k).1.1.1
  have hcs : ∀ i x, ‖sf i x‖ ^ 2 ≤ (∑ j, ‖t i j‖ ^ 2) * ∑ j, ‖Xa.w j x‖ ^ 2 :=
    fun i x => norm_comb_sq_le (t i) fun j => Xa.w j x
  have hK' : ∀ x ∈ X.dom, ∑ k, ‖Xa.w k x‖ ^ 2 ≤
      K * (‖sf 0 x‖ ^ 2 + ∑ i : Fin (nd X), ‖sf i.succ x‖ ^ 2) := fun x hx => by
    have := hK x hx
    rwa [Fin.sum_univ_succ] at this
  have hw0 : ∀ x ∈ X.dom, (∀ k : Fin (nd X), sf k.succ x = 0) → sf 0 x ≠ 0 := by
    intro x hx h0 h00
    have h1 := hK' x hx
    simp only [h0, h00, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, add_zero, mul_zero] at h1
    obtain ⟨k, hk⟩ := Xa.w_nz x hx
    have : 0 < ∑ k, ‖Xa.w k x‖ ^ 2 := Finset.sum_pos' (fun j _ => by positivity)
      ⟨k, Finset.mem_univ k, pow_pos (norm_pos_iff.2 hk) 2⟩
    linarith
  obtain ⟨C, hC, hCd, hCx⟩ :=
    GlobalTheory.CuspCompact.exists_compact_of_le_sum_pnorm_sq hLa hM2 r X Xa c0 hc0
  obtain ⟨δ, xs, hxs, hS, hinj⟩ := GlobalTheory.FiniteZeroOrbits.finite_orbits r X Xa.L (sf 0)
    (fun k => sf k.succ) (hsec 0) (fun k => hsec _) (fun x hx h0 => ⟨hw0 x hx h0, hdet x hx h0⟩)
    C hC hCd (fun x hx h0 => hCx x hx (hsm x hx (by
      have := pow_pos (norm_pos_iff.2 (hw0 x hx h0)) 2
      have h0' : ∀ k : Fin (nd X), sf k.succ x = 0 := h0
      simp only [h0', norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero]
      positivity)))
  have hxs0 : ∀ j, ∀ k : Fin (nd X), sf k.succ (xs j) = 0 := fun j =>
    (hS _ (hxs j)).2 ⟨j, (GlobalTheory.FiniteZeroOrbits.orbitSetoid X).iseqv.refl (xs j)⟩
  refine ⟨⟨sf 0, fun k => sf k.succ, hvan 0, fun k => hvan _, δ, xs, hxs, hS, hinj,
    fun j => hw0 _ (hxs j) (hxs0 j), fun j => hdet _ (hxs j) (hxs0 j), ⟨K, fun x hx => ?_⟩,
    ⟨∑ j, ‖t 0 j‖ ^ 2, fun x hx => ?_⟩,
    ⟨∑ i : Fin (nd X), ∑ j, ‖t i.succ j‖ ^ 2, fun x hx => ?_⟩, fun U hU hxU hsat => ?_⟩, rfl, rfl⟩
  · rw [sum_pnorm_sq_eq, sum_pnorm_sq_eq, pnorm_sq_eq, ← add_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hK' x hx) (sq_nonneg _)
  · rw [sum_pnorm_sq_eq, pnorm_sq_eq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hcs 0 x) (sq_nonneg _)
  · rw [sum_pnorm_sq_eq, sum_pnorm_sq_eq, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => hcs _ x
  · have hpos : ∀ x ∈ X.dom, x ∉ U → 0 < ∑ i : Fin (nd X), ‖sf i.succ x‖ ^ 2 := by
      intro x hx hxU'
      by_contra hle
      have hz : ∑ i : Fin (nd X), ‖sf i.succ x‖ ^ 2 = 0 :=
        le_antisymm (not_lt.1 hle) (Finset.sum_nonneg fun i _ => by positivity)
      have h0 : ∀ k : Fin (nd X), sf k.succ x = 0 := fun k => by
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 hz k (Finset.mem_univ k)
        simpa using this
      obtain ⟨j, γ, hγ, b, hb, he⟩ := (hS x hx).1 h0
      exact hxU' (he ▸ hsat _ (hxU j) γ hγ b hb)
    have hCU : IsCompact (C \ U) := hC.diff hU
    have hcont : ContinuousOn
        (fun x => (∑ k, ‖Xa.w k x‖ ^ 2) / ∑ i : Fin (nd X), ‖sf i.succ x‖ ^ 2) (C \ U) := by
      refine ContinuousOn.div ?_ ?_ fun x hx => (hpos x (hCd hx.1) hx.2).ne'
      · exact continuousOn_finsetSum _ fun k _ =>
          (((hwsec k).1.continuousOn.mono fun x hx => hCd hx.1).norm.pow 2)
      · exact continuousOn_finsetSum _ fun k _ =>
          (((hsec k.succ).1.continuousOn.mono fun x hx => hCd hx.1).norm.pow 2)
    obtain ⟨M, hM⟩ := (hCU.image_of_continuousOn hcont).bddAbove
    refine ⟨max M (|K| * (ε⁻¹ + 1)), fun x hx hxU' => ?_⟩
    rw [sum_pnorm_sq_eq, sum_pnorm_sq_eq, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hp := hpos x hx hxU'
    rcases lt_or_ge (∑ i : Fin (nd X), ‖sf i.succ x‖ ^ 2) (ε * ‖sf 0 x‖ ^ 2) with h | h
    · obtain ⟨γ, hγ, b, hb, hy⟩ := hCx x hx (hsm x hx h)
      have hyU : lact γ (rmul x b) ∉ U := by
        intro hU'
        obtain ⟨γ', hγ', b', hb', he⟩ := (GlobalTheory.FiniteZeroOrbits.orbitSetoid X).iseqv.symm
          (show (GlobalTheory.FiniteZeroOrbits.orbitSetoid X).r x (lact γ (rmul x b)) from ⟨γ, hγ, b, hb, rfl⟩)
        exact hxU' (he ▸ hsat _ hU' γ' hγ' b' hb')
      have h1 := hM ⟨_, ⟨hy, hyU⟩, rfl⟩
      have hb0 : ‖bchar Xa.L b‖ ^ 2 ≠ 0 := (pow_pos (norm_pos_iff.2 (OntoE.bchar_ne X _ hb)) 2).ne'
      simp only at h1
      rw [sum_norm_sq_orbit X Xa.L Xa.w hwsec hγ hx hb,
        sum_norm_sq_orbit X Xa.L (fun k : Fin (nd X) => sf k.succ) (fun k => hsec _) hγ hx hb,
        mul_div_mul_left _ _ hb0, div_le_iff₀ hp] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le)
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le)
      have h2 : ‖sf 0 x‖ ^ 2 ≤ ε⁻¹ * ∑ i : Fin (nd X), ‖sf i.succ x‖ ^ 2 := by
        rw [le_inv_mul_iff₀ hε]; exact h
      calc _ ≤ K * (‖sf 0 x‖ ^ 2 + ∑ i : Fin (nd X), ‖sf i.succ x‖ ^ 2) := hK' x hx
        _ ≤ |K| * (‖sf 0 x‖ ^ 2 + ∑ i : Fin (nd X), ‖sf i.succ x‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
        _ ≤ |K| * (ε⁻¹ * ∑ i : Fin (nd X), ‖sf i.succ x‖ ^ 2 + ∑ i : Fin (nd X), ‖sf i.succ x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg K)
        _ = _ := by ring
end GlobalTheory.FlatPoints
