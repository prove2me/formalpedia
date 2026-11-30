-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.IW.nbhd_avoid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:41:00.356141+00:00
-- url     : https://prove2.me/submissions/969fb57c-c4f7-4e72-9b87-a53fa3e3945a

import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_0a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfJ
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_a6.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfK
import Theorems.hex_a0.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_cpt_diff
import Theorems.hex_e2.hex_9b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_det_cpt
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.IW
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter
open scoped ContDiff Matrix
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.IW
theorem _root_.solution (x0 : Frame X.Ψ r) (hx0 : ∀ τ, (mat x0 τ).det ≠ 0) {K : Set (V (nd X))}
    (hK : IsCompact K) {x1 : Frame X.Ψ r}
    (hx1 : ∀ z ∈ K, ∀ b ∈ Bor X.Ψ r, x1 ≠ rmul (cpt X x0 z) b) (hx1d : ∀ τ, (mat x1 τ).det ≠ 0) :
    ∃ N ∈ 𝓝 x1, ∀ x ∈ N, ∀ z ∈ K, ∀ b ∈ Bor X.Ψ r, x ≠ rmul (cpt X x0 z) b := by
  have hc := (cpt_diff X x0).continuous
  have hcont : ∀ (τ : X.Ψ) (a c : Fin r), Continuous fun p : Frame X.Ψ r × V (nd X) =>
      ((mat (cpt X x0 p.2) τ).adjugate * mat p.1 τ) a c := by
    intro τ a c
    have h1 : Continuous fun p : Frame X.Ψ r × V (nd X) => mat (cpt X x0 p.2) τ := by
      first
        | exact (continuous_apply τ).comp (hc.comp continuous_snd)
        | (unfold mat; fun_prop)
    have h2 : Continuous fun p : Frame X.Ψ r × V (nd X) => mat p.1 τ := by
      first
        | exact (continuous_apply τ).comp continuous_fst
        | (unfold mat; fun_prop)
    exact (h1.matrix_adjugate.matrix_mul h2).matrix_elem a c
  have hx1P : ∀ z ∈ K, ∃ (τ : X.Ψ) (a c : Fin r), c < a ∧
      ((mat (cpt X x0 z) τ).adjugate * mat x1 τ) a c ≠ 0 := by
    intro z hz
    by_contra hneg
    push_neg at hneg
    have hdc : ∀ τ, (mat (cpt X x0 z) τ).det ≠ 0 := fun τ => by
      rw [det_cpt X x0 z τ]
      exact hx0 τ
    have hu : ∀ τ, IsUnit (mat (cpt X x0 z) τ).det := fun τ => isUnit_iff_ne_zero.2 (hdc τ)
    refine hx1 z hz (fun τ => (mat (cpt X x0 z) τ)⁻¹ * mat x1 τ) ?_ ?_
    · intro τ
      refine ⟨?_, fun a c hca => ?_⟩
      · show ((mat (cpt X x0 z) τ)⁻¹ * mat x1 τ).det ≠ 0
        rw [Matrix.det_mul]
        exact mul_ne_zero (Matrix.isUnit_nonsing_inv_det _ (hu τ)).ne_zero (hx1d τ)
      · show ((mat (cpt X x0 z) τ)⁻¹ * mat x1 τ) a c = 0
        rw [Matrix.inv_def, Matrix.smul_mul, Matrix.smul_apply, hneg τ a c hca, smul_zero]
    · funext τ
      show mat x1 τ = mat (cpt X x0 z) τ * ((mat (cpt X x0 z) τ)⁻¹ * mat x1 τ)
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hu τ), Matrix.one_mul]
  have hev : ∀ᶠ x in 𝓝 x1, ∀ z ∈ K, ∃ (τ : X.Ψ) (a c : Fin r), c < a ∧
      ((mat (cpt X x0 z) τ).adjugate * mat x τ) a c ≠ 0 := by
    refine hK.eventually_forall_of_forall_eventually fun z hz => ?_
    obtain ⟨τ, a, c, hca, hne⟩ := hx1P z hz
    have hO : IsOpen {p : Frame X.Ψ r × V (nd X) |
        ((mat (cpt X x0 p.2) τ).adjugate * mat p.1 τ) a c ≠ 0} :=
      isOpen_ne_fun (hcont τ a c) continuous_const
    have hmem : ((x1, z) : Frame X.Ψ r × V (nd X)) ∈ {p : Frame X.Ψ r × V (nd X) |
        ((mat (cpt X x0 p.2) τ).adjugate * mat p.1 τ) a c ≠ 0} := hne
    filter_upwards [hO.mem_nhds hmem] with p hp
    exact ⟨τ, a, c, hca, hp⟩
  obtain ⟨N, hN, hNp⟩ := Filter.eventually_iff_exists_mem.1 hev
  refine ⟨N, hN, fun x hx z hz b hb heq => ?_⟩
  obtain ⟨τ, a, c, hca, hne⟩ := hNp x hx z hz
  apply hne
  rw [heq]
  show ((mat (cpt X x0 z) τ).adjugate * (mat (cpt X x0 z) τ * mat b τ)) a c = 0
  have hz0 : mat b τ a c = 0 := (hb τ).2 a c hca
  rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply,
    hz0, smul_zero]
end ReciprocityTheory.ChartRestriction.G.AR.Up.IW
