-- Prove2me | solution 1 for SeveralComplexVariables.equicontinuous_of_holomorphic_bounded_on_compacts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:20:36.898406+00:00
-- url     : https://prove2.me/submissions/85db3749-00fe-4410-837d-93408e7eb9d6

module
public import Definitions.hex_9d.hex_05.Def_SeveralComplexVariables_FunctionSpace
public import Definitions.hex_c0.hex_f5.Def_SeveralComplexVariables_LocallyBounded
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.UniformSpace.Ascoli
public import Definitions.hex_51.hex_de.Def_SeveralComplexVariables_Montel
public import Theorems.hex_42.hex_c4.Thm_AnalyticOnNhd_analyticAt_update
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
public import Theorems.hex_70.hex_19.Thm_SeveralComplexVariables_norm_sub_le_of_separately_analytic_bounded
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii



set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function Metric Set
open scoped Classical Topology
open SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
omit [CompleteSpace F]
namespace SeveralComplexVariables
theorem _root_.solution
    {U : TopologicalSpace.Opens (ι → ℂ)} {S : Set (HolomorphicMap U F)}
    (hb : ∀ K ⊆ (U : Set (ι → ℂ)), IsCompact K → ∃ M : ℝ,
      ∀ f ∈ S, ∀ z ∈ K, ‖openExtension U f.val z‖ ≤ M) :
    Equicontinuous (fun f : S => (f.val.val : U → F)) := by
  intro c
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  obtain ⟨R, hR, hRU⟩ := nhds_basis_closedBall.mem_iff.mp (U.isOpen.mem_nhds c.property)
  obtain ⟨M, hM⟩ := hb (closedBall (c : ι → ℂ) R) hRU (isCompact_closedBall _ _)
  let r := R / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have htwo : 2 * r = R := by dsimp [r]; ring
  let C : ℝ := (Fintype.card ι : ℝ) * (max M 0 / r)
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (div_nonneg (le_max_right _ _) hr.le)
  refine ⟨min r (ε / (C + 1)), lt_min hr (div_pos hε (by positivity)), ?_⟩
  intro w hw f
  have hwr : dist (w : ι → ℂ) c < r := (lt_min_iff.mp hw).1
  have hwe : dist (w : ι → ℂ) c < ε / (C + 1) := (lt_min_iff.mp hw).2
  have ha : ∀ z ∈ closedBall (c : ι → ℂ) (2 * r), ∀ i,
      AnalyticAt ℂ (fun v => openExtension U f.val.val (update z i v)) (z i) := by
    intro z hz i
    exact f.val.property.analyticAt_update (hRU (by simpa only [htwo] using hz)) i
  have hbound : ∀ z ∈ closedBall (c : ι → ℂ) (2 * r),
      ‖openExtension U f.val.val z‖ ≤ max M 0 := by
    intro z hz
    exact (hM f.val f.property z (by simpa only [htwo] using hz)).trans (le_max_left _ _)
  have hn := norm_sub_le_of_separately_analytic_bounded hr ha hbound
    (mem_closedBall_self hr.le) (mem_closedBall.mpr hwr.le)
  simp only [openExtension_coe] at hn
  rw [dist_comm, dist_eq_norm]
  have hlt : (C + 1) * dist (w : ι → ℂ) c < ε := by
    nlinarith [(lt_div_iff₀ (by positivity : 0 < C + 1)).mp hwe]
  have hn' : ‖f.val.val w - f.val.val c‖ ≤ C * dist (w : ι → ℂ) c := by
    simpa only [C, dist_eq_norm] using hn
  nlinarith [show 0 ≤ dist (w : ι → ℂ) (c : ι → ℂ) from dist_nonneg]
end SeveralComplexVariables
