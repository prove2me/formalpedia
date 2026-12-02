-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.Y.dbar_flat_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:36:36.996898+00:00
-- url     : https://prove2.me/submissions/34fa2692-4132-49c1-bc7b-8e145467ed3b

import Definitions.hex_90.hex_70.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FlatCalc
import Definitions.hex_b9.hex_1b.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FlatLocA
import Definitions.hex_aa.hex_12.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FlatLoc
import Theorems.hex_14.hex_4f.Thm_ReciprocityTheory_L2DbarEstimates_Y_flL_inverse
import Theorems.hex_51.hex_95.Thm_ReciprocityTheory_L2DbarEstimates_Ck_db
import Theorems.hex_c0.hex_8a.Thm_ReciprocityTheory_L2DbarEstimates_Y_flA_wdb_comp
import Theorems.hex_f9.hex_23.Thm_ReciprocityTheory_L2DbarEstimates_wdb_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace ReciprocityTheory.L2DbarEstimates.Y
open MeasureTheory Filter Topology WeightedAtlas
open scoped ContDiff ENNReal Pointwise Matrix
noncomputable section
universe u
section Helpers
variable {n : ℕ} {Y : Type u} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] {ι : Type*} {La : Type*} [AddCommGroup La]
  (A : WeightedAtlas n Y ι La) {L : La} {N : ℕ} {w : Fin N → ι → Y → ℂ} {w0 : ι → Y → ℂ}
  {s : Fin n → ι → Y → ℂ} {De : MvPolynomial (Fin n) ℂ}
end Helpers
section Det
variable {n : ℕ}
end Det
private theorem chart_symm_eventuallyEq_of_isChart' {n : ℕ} {M : Type*} [TopologicalSpace M] {z : M → V n} {E E' : OpenPartialHomeomorph M (V n)}
    (hE : IsChart n z E) (hE' : IsChart n z E') {q : M} (hq : q ∈ E.source) (hq' : q ∈ E'.source) :
    (E.symm : V n → M) =ᶠ[𝓝 (z q)] E'.symm := by
  have h1 : z q = E q := hE hq
  have h2 : z q = E' q := hE' hq'
  have hW : IsOpen (E.source ∩ E'.source) := E.open_source.inter E'.open_source
  have hc := E.continuousAt_symm (E.map_source hq)
  rw [ContinuousAt, E.left_inv hq] at hc
  have ha : ∀ᶠ v in 𝓝 (E q), E.symm v ∈ E.source ∩ E'.source :=
    hc.eventually_mem (hW.mem_nhds ⟨hq, hq'⟩)
  have hb : E'.target ∈ 𝓝 (E q) := by
    rw [← h1, h2]
    exact E'.open_target.mem_nhds (E'.map_source hq')
  rw [h1]
  filter_upwards [ha, E.open_target.mem_nhds (E.map_source hq), hb] with v h3 h4 h5
  apply E'.injOn h3.2 (E'.map_target h5)
  rw [E'.right_inv h5, ← hE' h3.2, hE h3.1, E.right_inv h4]
private theorem db_eq_wdb_comp_chart_symm' {n : ℕ} {M : Type*} [TopologicalSpace M] {z : M → V n} {E : OpenPartialHomeomorph M (V n)} (hE : IsChart n z E)
    {x : M} (hx : x ∈ E.source) (j : Fin n) (G : M → ℂ) :
    db n z j G x = wdb n j (G ∘ E.symm) (z x) := by
  unfold db
  have h : ∃ e : OpenPartialHomeomorph M (V n), IsChart n z e ∧ x ∈ e.source := ⟨E, hE, hx⟩
  rw [dif_pos h]
  obtain ⟨hc, hxc⟩ := Classical.choose_spec h
  apply wdb_congr
  filter_upwards [chart_symm_eventuallyEq_of_isChart' hc hE hxc hx] with v hv
  simp only [Function.comp_apply, hv]
private theorem ofLp_apply_toLp_eq_sum_mul_basis {n : ℕ} (T : V n →L[ℂ] V n) (η : Fin n → ℂ) (b : Fin n) :
    (T (WithLp.toLp 2 η)).ofLp b = ∑ j, η j * (T (bas n j)).ofLp b := by
  have h := (EuclideanSpace.basisFun (Fin n) ℂ).sum_repr (WithLp.toLp 2 η)
  simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at h
  conv_lhs => rw [← h]
  simp [map_sum, bas, smul_eq_mul]
end
end ReciprocityTheory.L2DbarEstimates.Y
end

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y
open MeasureTheory Filter Topology WeightedAtlas
open scoped ContDiff ENNReal Pointwise Matrix
noncomputable section
universe u
namespace ReciprocityTheory.L2DbarEstimates.Y
theorem _root_.solution {n : ℕ} {Y : Type u} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] {ι : Type*} {La : Type*} [AddCommGroup La] (A : WeightedAtlas n Y ι La) {L : La} {N : ℕ} {w : Fin N → ι → Y → ℂ} {w0 : ι → Y → ℂ} {s : Fin n → ι → Y → ℂ} {De : MvPolynomial (Fin n) ℂ} (hD : A.D0 L w w0 s) (hF : A.Flat w0 s De) (u : Y → ℂ) (i : ι) (x : A.Mset w0 s De)
    (hx : (x : Y) ∈ (A.chart i).source)
    (hu : ContDiffAt ℝ ∞ (u ∘ (A.chart i).symm) (A.chart i x)) (ξ : Fin n → ℂ) :
    A.dbarAt i (fun _ => u) x ξ =
      dbarDot n (flatStein A hD hF).z (fun y : A.Mset w0 s De => u y) x
        (fun k => jz A w0 s i x (WithLp.toLp 2 ξ) k) := by

  obtain ⟨E, hxE, hfE⟩ := hF.localHomeo x
  have hE : IsChart n (flatStein A hD hF).z E := fun q _ => congrFun hfE q
  have hEx : E.symm (E x) = x := E.left_inv hxE
  have hi : ((E.symm (E x) : A.Mset w0 s De) : Y) ∈ (A.chart i).source := by
    rw [hEx]; exact hx
  obtain ⟨hG, hsrc, hJ⟩ := flL_inverse A hD hF E hE (E x) (E.map_source hxE) i hi
  rw [hEx] at hJ
  have hzx : (flatStein A hD hF).z x = E x := hE hxE
  have hU1 : DifferentiableAt ℝ (u ∘ (A.chart i).symm)
      (A.chart i ((E.symm (E x) : A.Mset w0 s De) : Y)) := by
    rw [hEx]; exact hu.differentiableAt (by simp)
  have hG1 : DifferentiableAt ℂ (fun v' => A.chart i (E.symm v' : Y)) (E x) :=
    hG.differentiableAt (by simp)
  have hcomp : (fun y : A.Mset w0 s De => u y) ∘ E.symm =ᶠ[𝓝 (E x)]
      (u ∘ (A.chart i).symm) ∘ (fun v' => A.chart i (E.symm v' : Y)) := by
    filter_upwards [hsrc] with v' h
    simp only [Function.comp_apply, (A.chart i).left_inv h]
  have step : ∀ j, db n (flatStein A hD hF).z j (fun y : A.Mset w0 s De => u y) x =
      ∑ b, wdb n b (u ∘ (A.chart i).symm) (A.chart i x) * (starRingEnd ℂ)
        ((fderiv ℂ (fun v' => A.chart i (E.symm v' : Y)) (E x) (bas n j)).ofLp b) := by
    intro j
    rw [db_eq_wdb_comp_chart_symm' hE hxE, hzx, wdb_congr hcomp, flA_wdb_comp (U := u ∘ (A.chart i).symm)
      (G := fun v' => A.chart i (E.symm v' : Y)) (y := E x) hU1 hG1]
    simp only [hEx]
  have hJ' : fderiv ℂ (fun v' => A.chart i (E.symm v' : Y)) (E x)
      (WithLp.toLp 2 (fun k => jz A w0 s i x (WithLp.toLp 2 ξ) k)) = WithLp.toLp 2 ξ := hJ _
  unfold dbarDot WeightedAtlas.dbarAt
  simp only [step, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hb : ξ b = ∑ j, jz A w0 s i x (WithLp.toLp 2 ξ) j *
      (fderiv ℂ (fun v' => A.chart i (E.symm v' : Y)) (E x) (bas n j)).ofLp b := by
    have h1 := ofLp_apply_toLp_eq_sum_mul_basis (fderiv ℂ (fun v' => A.chart i (E.symm v' : Y)) (E x))
      (fun k => jz A w0 s i x (WithLp.toLp 2 ξ) k) b
    rw [hJ'] at h1
    exact h1
  rw [hb, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul]
  ring
end ReciprocityTheory.L2DbarEstimates.Y
