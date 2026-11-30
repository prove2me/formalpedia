-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_SheetChartHolo_proof_4843a8b92914
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:46:14.040443+00:00
-- url     : https://prove2.me/submissions/e55c8ac9-1bf8-4bd6-ad45-747b9181a5bc

import Mathlib
import Definitions.hex_ab.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsSheetChartHolo
import Definitions.hex_24.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PSheetChartHolo
import Theorems.hex_3d.hex_53.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_SheetChartHolo_coordDiv_null_19be9253180e
import Theorems.hex_1b.hex_35.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_SheetChartHolo_patchMap_eq_23a6e8825fc6
import Theorems.hex_68.hex_30.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_SheetChartHolo_patchMap_analyticAt_db543869e380
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_81.hex_54.Thm_P2M_GroundTheory_Heights__Heights_Regular_PotentialCharts_mid_subset_source_96b409876f03
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.Regular (RegChartData)
open ReciprocityTheory.AnForm.A (coordDiv)
open ReciprocityTheory.AnForm.M (IsCompatChart)
open GroundTheory.Heights₂.Heights.LowerBoundFree.SheetChartHolo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.SheetChartHolo
theorem _root_.solution : SheetChartHolo.Statement := by
  intro K _ ι _ P n M R Q
  classical

  have hpatch : ∀ x : M.Xc, ∃ (j : Fin R.N) (U : Set M.Xc) (s : M.Xc → (Σ k, ι k) → ℂ),
      IsOpen U ∧ x ∈ U ∧ x ∈ (R.chart j).source ∧ (∀ y ∈ U, s y ∈ mcPts P ∧ M.proj (s y) = y) ∧
        ∀ p, M.atlas.HoloOn U fun y => s y p := by
    intro x
    obtain ⟨j, hj⟩ := R.cover x
    obtain ⟨U, hU, hxU, s, hs, hsh⟩ := M.sections x
    exact ⟨j, U, s, hU, hxU, R.mid_subset_source j (R.inner_subset_mid j hj), hs, hsh⟩
  choose j U s hU hxU hxj hs hsh using hpatch

  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x => U x ∩ (R.chart (j x)).source)
    (fun x => (hU x).inter (R.chart (j x)).open_source)
    (fun x _ => Set.mem_iUnion.2 ⟨x, hxU x, hxj x⟩)
  let F : M.Xc → (Fin n → ℂ) → (Fin n → ℂ) := fun x => patchMap Q (R.chart (j x)) (s x)
  let V : M.Xc → Set (Fin n → ℂ) := fun x => {ξ | ξ ∈ (R.chart (j x)).target ∧
    (R.chart (j x)).symm ξ ∈ U x ∧ Q (segre (s x ((R.chart (j x)).symm ξ))) 0 ≠ 0}
  have hF : ∀ x, ∀ ξ ∈ V x, AnalyticAt ℂ (F x) ξ := fun x ξ hξ =>
    patchMap_analyticAt M Q _ (R.compat (j x)) (U x) (s x) (hsh x) hξ.1 hξ.2.1 hξ.2.2
  let f' : M.Xc → (Fin n → ℂ) → ((Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) := fun x ξ =>
    (fderiv ℂ (F x) ξ).restrictScalars ℝ
  let Crit : M.Xc → Set (Fin n → ℂ) := fun x => {ξ | ξ ∈ V x ∧ (f' x ξ).det = 0}

  let B : Set (Fin n → ℂ) :=
    ⋃ x ∈ (t : Set M.Xc), (F x '' (V x ∩ coordDiv (R.S (j x))) ∪ F x '' Crit x)
  have hB : volume B = 0 := by
    refine (measure_biUnion_null_iff t.countable_toSet).2 fun x _ => measure_union_null ?_ ?_
    · refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_
        (measure_mono_null Set.inter_subset_right (coordDiv_null _))
      intro ξ hξ
      exact ((hF x ξ hξ.1).differentiableAt.restrictScalars ℝ).differentiableWithinAt
    · refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := f' x)
        (fun ξ hξ => ?_) (fun ξ hξ => hξ.2)
      exact ((hF x ξ hξ.1).differentiableAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  rw [ae_iff]
  refine measure_mono_null ?_ hB
  intro y hy
  simp only [Set.mem_ofPred_eq] at hy
  by_contra hyB
  apply hy
  intro w γ hγ
  obtain ⟨-, hev⟩ := hγ
  have hev0 := hev.self_of_nhds

  obtain ⟨x, hxt, hxU', hxsrc⟩ : ∃ x ∈ t, M.proj (γ y) ∈ U x ∧
      M.proj (γ y) ∈ (R.chart (j x)).source := by
    have h := ht (Set.mem_univ (M.proj (γ y)))
    simp only [Set.mem_iUnion] at h
    obtain ⟨x, hx, h⟩ := h
    exact ⟨x, hx, h⟩
  set ψ := R.chart (j x) with hψ
  set ξ0 := ψ (M.proj (γ y)) with hξ0
  obtain ⟨hne0, hFy⟩ := patchMap_eq M Q ψ (s x) hev0.2.1 rfl hxsrc (hs x _ hxU') hev0.2.2
  have hξ0V : ξ0 ∈ V x := ⟨ψ.map_source hxsrc, by rw [ψ.left_inv hxsrc]; exact hxU', hne0⟩
  have hξ0div : ξ0 ∉ coordDiv (R.S (j x)) := fun h =>
    hyB (Set.mem_biUnion hxt (Or.inl ⟨ξ0, ⟨hξ0V, h⟩, hFy⟩))
  have hξ0crit : (f' x ξ0).det ≠ 0 := fun h =>
    hyB (Set.mem_biUnion hxt (Or.inr ⟨ξ0, ⟨hξ0V, h⟩, hFy⟩))
  have hYo : M.proj (γ y) ∈ R.Yo := (R.mem_Yo (j x) _ hxsrc).2 hξ0div
  refine ⟨j x, hxsrc, hYo, ?_⟩

  have hbij : Function.Bijective (fderiv ℂ (F x) ξ0) := by
    have hu : IsUnit (LinearMap.det ((f' x ξ0 : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) :
        (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ))) := isUnit_iff_ne_zero.2 hξ0crit
    have h2 := (Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det
      ((f' x ξ0 : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ))).2 hu)
    exact h2
  let e : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) :=
    ContinuousLinearEquiv.ofBijective (fderiv ℂ (F x) ξ0)
      (LinearMap.ker_eq_bot.2 hbij.1) (LinearMap.range_eq_top.2 hbij.2)
  have hcd : ContDiffAt ℂ 1 (F x) ξ0 := (hF x ξ0 hξ0V).contDiffAt
  have hder : HasFDerivAt (F x) (e : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) ξ0 := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact (hF x ξ0 hξ0V).differentiableAt.hasFDerivAt
  have hn1 : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero

  set G := hcd.localInverse hder hn1 with hGdef
  have hG : ContDiffAt ℂ 1 G y := by
    have := hcd.to_localInverse hder hn1
    have hFy' : F x ξ0 = y := hFy
    rwa [hFy'] at this
  have hleft : ∀ᶠ ξ in 𝓝 ξ0, G (F x ξ) = ξ :=
    (hcd.hasStrictFDerivAt' hder hn1).eventually_left_inverse

  have hmem : ∀ᶠ y' in 𝓝 y, γ y' ∈ mcPts P := hev.mono fun _ h => h.2.1
  have hpc : Tendsto (fun y' => M.proj (γ y')) (𝓝 y) (𝓝 (M.proj (γ y))) :=
    (M.cont _ hev0.2.1).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hev0.1.continuousAt, hmem⟩)
  have hsrc_ev : ∀ᶠ y' in 𝓝 y, M.proj (γ y') ∈ U x ∩ ψ.source :=
    hpc (((hU x).inter ψ.open_source).mem_nhds ⟨hxU', hxsrc⟩)
  have hφc : Tendsto (fun y' => ψ (M.proj (γ y'))) (𝓝 y) (𝓝 ξ0) :=
    (ψ.continuousAt hxsrc).tendsto.comp hpc
  have heq : ∀ᶠ y' in 𝓝 y, ψ (M.proj (γ y')) = G y' := by
    filter_upwards [hsrc_ev, hev, hφc.eventually hleft] with y' h1 h2 h3
    have h4 := (patchMap_eq M Q ψ (s x) h2.2.1 rfl h1.2 (hs x _ h1.1) h2.2.2).2
    rw [← h3]
    exact congrArg G h4
  have hGd : ∀ᶠ y' in 𝓝 y, DifferentiableAt ℂ G y' :=
    (hG.eventually (by simp)).mono fun _ h => h.differentiableAt one_ne_zero
  filter_upwards [hsrc_ev, heq.eventually_nhds, hGd] with y' h1 h2 h3
  exact ⟨h1.2, h3.congr_of_eventuallyEq h2⟩
end GroundTheory.Heights₂.Heights.LowerBoundFree.SheetChartHolo
