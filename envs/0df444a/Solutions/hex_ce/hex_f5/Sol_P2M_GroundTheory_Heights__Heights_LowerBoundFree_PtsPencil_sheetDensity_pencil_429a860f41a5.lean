-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_sheetDensity_pencil_429a860f41a5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:01:27.826769+00:00
-- url     : https://prove2.me/submissions/7de59115-3a0d-4843-8ce6-31c0da7ae822

import Mathlib
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_06.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterOsgood
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_a8.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_POmNPolyPencil
import Theorems.hex_a7.hex_17.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_cxHessian_lin_8154664422a0
import Theorems.hex_b1.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_mixedDisc_eq_mdisc_08ad6c61a421
import Theorems.hex_12.hex_d1.Thm_ReciprocityTheory_AnForm_A_det_smul_add_smul_eq_sum_mdisc
import Theorems.hex_1e.hex_31.Thm_ReciprocityTheory_AnForm_A_mdisc_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree.PtsPencil
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.PtsPencil
theorem _root_.solution {e : ℕ} (Q : Ideal (MRing ι))
    (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)) {α β : ((Σ k, ι k) → ℂ) → ℝ}
    (hα : IsC2AlongSheets Q Ψ α) (hβ : IsC2AlongSheets Q Ψ β) (a b : ℝ)
    {φ : Fin e → ((Σ k, ι k) → ℂ) → ℝ} (hφ : ∀ j, ∀ z ∈ mcPts Q, φ j z = a * α z + b * β z)
    (g : ((Σ k, ι k) → ℂ) → ℝ) (y : Fin e → ℂ) (w : ((k : K) → ι k) → ℂ) :
    sheetDensity Q Ψ φ g y w = ∑ i ∈ Finset.range (e + 1),
      (e.choose i : ℝ) * b ^ i * a ^ (e - i) * sheetDensity Q Ψ (mixW α β i) g y w := by
  by_cases hγ : ∃ γ, IsSheet Q Ψ y w γ
  · simp only [sheetDensity, dif_pos hγ]
    have hs : IsSheet Q Ψ y w hγ.choose := hγ.choose_spec
    have hmc : ∀ᶠ y' in 𝓝 y, hγ.choose y' ∈ mcPts Q := hs.2.mono fun _ h => h.2.1
    have hHφ : (fun k => cxHessian (fun y' => φ k (hγ.choose y')) y) = fun _ =>
        (a : ℂ) • cxHessian (fun y' => α (hγ.choose y')) y +
          (b : ℂ) • cxHessian (fun y' => β (hγ.choose y')) y :=
      funext fun k => cxHessian_lin a b (hα y w _ hs) (hβ y w _ hs)
        (hmc.mono fun y' hy' => hφ k _ hy')
    have hHmix : ∀ i, (fun k : Fin e => cxHessian (fun y' => mixW α β i k (hγ.choose y')) y) =
        fun k : Fin e => if (k : ℕ) < i then cxHessian (fun y' => β (hγ.choose y')) y
          else cxHessian (fun y' => α (hγ.choose y')) y := by
      intro i
      funext k
      unfold mixW
      split_ifs <;> rfl
    simp only [maDensity, hHφ, hHmix, mixedDisc_eq_mdisc, ReciprocityTheory.AnForm.A.mdisc_const]
    rw [add_comm, ReciprocityTheory.AnForm.A.det_smul_add_smul_eq_sum_mdisc, Complex.re_sum, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc : (e.choose i : ℂ) * (b : ℂ) ^ i * (a : ℂ) ^ (e - i) =
        (((e.choose i : ℝ) * b ^ i * a ^ (e - i) : ℝ) : ℂ) := by push_cast; ring
    rw [hc, Complex.re_ofReal_mul]
    ring
  · simp only [sheetDensity, dif_neg hγ, mul_zero, Finset.sum_const_zero]
end GroundTheory.Heights₂.Heights.LowerBoundFree.PtsPencil
