-- Prove2me | solution 1 for GlobalTheory.FibreVol.lintegral_box_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T13:24:53.49568+00:00
-- url     : https://prove2.me/submissions/48a0f0dd-ba5c-4c32-9688-19e3a57bc5e4

import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_04.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PhaseFrame
import Definitions.hex_bb.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ContinuousOnRmul
import Definitions.hex_ae.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPfB
import Definitions.hex_c3.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpCStatementPfA
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_94.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfC
import Definitions.hex_92.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfC
import Definitions.hex_16.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarSpecialUnitaryProductChartFormula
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
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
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
open NumberField MeasureTheory Matrix Filter Topology GlobalTheory.SUVol GlobalTheory.RiemConst ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates
open scoped ENNReal
open GlobalTheory GlobalTheory.FibreVol
namespace GlobalTheory.FibreVol
theorem _root_.solution (ι κ : Type) [Fintype ι] [Fintype κ] (f : (ι → κ → ℝ) → ℝ≥0∞)
    (hf : Measurable f)
    (hper : ∀ θ θ' : ι → κ → ℝ, (∀ i k, ∃ n : ℤ, θ' i k = θ i k + 2 * Real.pi * n) → f θ' = f θ)
    (θ0 : ι → κ → ℝ) :
    ∫⁻ θ in {θ : ι → κ → ℝ | ∀ i k, θ i k ∈ Set.Ioc (-Real.pi) Real.pi}, f (θ0 + θ) =
      ∫⁻ θ in {θ : ι → κ → ℝ | ∀ i k, θ i k ∈ Set.Ioc (-Real.pi) Real.pi}, f θ := by
  haveI hp : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let R : AddCircle (2 * Real.pi) → ℝ := fun u => (AddCircle.measurableEquivIoc (2 * Real.pi) (-Real.pi) u : ℝ)
  have hR : Measurable R := measurable_subtype_coe.comp (AddCircle.measurableEquivIoc _ _).measurable
  have hRθ : ∀ θ : ℝ, ∃ n : ℤ, R θ = θ + 2 * Real.pi * n := by
    intro θ
    refine ⟨-toIocDiv hp.out (-Real.pi) θ, ?_⟩
    have h1 : R θ = toIocMod hp.out (-Real.pi) θ := by
      simp [R, AddCircle.measurableEquivIoc, AddCircle.equivIoc]
    have h2 := toIocMod_add_toIocDiv_zsmul hp.out (-Real.pi) θ
    rw [zsmul_eq_mul] at h2
    rw [h1]; push_cast; linarith
  let e : (ι → κ → ℝ) → (ι → κ → AddCircle (2 * Real.pi)) := fun θ i k => (θ i k : AddCircle (2 * Real.pi))
  let g : (ι → κ → AddCircle (2 * Real.pi)) → ℝ≥0∞ := fun u => f fun i k => R (u i k)
  have hg : Measurable g := hf.comp (measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun k =>
    hR.comp ((measurable_pi_apply k).comp (measurable_pi_apply i)))
  have hge : ∀ θ, g (e θ) = f θ := fun θ => hper _ _ fun i k => hRθ (θ i k)
  have hbox : {θ : ι → κ → ℝ | ∀ i k, θ i k ∈ Set.Ioc (-Real.pi) Real.pi} =
      Set.univ.pi fun _ : ι => Set.univ.pi fun _ : κ => Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]
    ext θ; simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies]
  have hmeas : (volume : Measure (ι → κ → ℝ)).restrict
      {θ : ι → κ → ℝ | ∀ i k, θ i k ∈ Set.Ioc (-Real.pi) Real.pi} =
      Measure.pi fun _ : ι => Measure.pi fun _ : κ =>
        (volume : Measure ℝ).restrict (Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi)) := by
    rw [hbox, volume_pi, Measure.restrict_pi_pi]
    congr 1; funext i
    rw [volume_pi, Measure.restrict_pi_pi]
  have hmp : MeasurePreserving e ((volume : Measure (ι → κ → ℝ)).restrict
      {θ : ι → κ → ℝ | ∀ i k, θ i k ∈ Set.Ioc (-Real.pi) Real.pi}) volume := by
    rw [hmeas, volume_pi]
    refine measurePreserving_pi (fun _ : ι => Measure.pi fun _ : κ =>
        (volume : Measure ℝ).restrict (Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi)))
      (fun _ : ι => (volume : Measure (κ → AddCircle (2 * Real.pi))))
      (f := fun _ a k => (a k : AddCircle (2 * Real.pi))) fun i => ?_
    rw [volume_pi]
    exact measurePreserving_pi (fun _ : κ => (volume : Measure ℝ).restrict (Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi)))
      (fun _ : κ => (volume : Measure (AddCircle (2 * Real.pi))))
      (f := fun _ (y : ℝ) => (y : AddCircle (2 * Real.pi)))
      fun k => AddCircle.measurePreserving_mk (2 * Real.pi) (-Real.pi)
  have hadd : ∀ θ, e (θ0 + θ) = e θ0 + e θ := by
    intro θ; funext i k; simp [e]
  calc ∫⁻ θ in {θ : ι → κ → ℝ | ∀ i k, θ i k ∈ Set.Ioc (-Real.pi) Real.pi}, f (θ0 + θ)
      = ∫⁻ θ in {θ : ι → κ → ℝ | ∀ i k, θ i k ∈ Set.Ioc (-Real.pi) Real.pi}, (fun u => g (e θ0 + u)) (e θ) := by
        refine lintegral_congr fun θ => ?_
        simp only [← hadd, hge]
    _ = ∫⁻ u, g (e θ0 + u) := hmp.lintegral_comp (hg.comp (measurable_const_add _))
    _ = ∫⁻ u, g u := lintegral_add_left_eq_self g (e θ0)
    _ = ∫⁻ θ in {θ : ι → κ → ℝ | ∀ i k, θ i k ∈ Set.Ioc (-Real.pi) Real.pi}, g (e θ) := (hmp.lintegral_comp hg).symm
    _ = _ := lintegral_congr fun θ => hge θ
end GlobalTheory.FibreVol
