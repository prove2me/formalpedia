-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_integrable_of_nodes_0446c0762c83
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:33:47.46547+00:00
-- url     : https://prove2.me/submissions/29d5b910-a2f0-4a9b-84d2-e8403cb8ccbd

import Mathlib
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_06.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterOsgood
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_a8.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_POmNPolyPencil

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
open Matrix
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.PtsPencil
theorem _root_.solution {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {N : ℕ} (M : ℕ → Y → ℝ)
    (h : ∀ j : Fin N, Integrable (fun y => ∑ i ∈ Finset.range N,
      (1 / (((j : ℕ) + 1 : ℕ) : ℝ)) ^ i * M i y) μ) :
    ∀ i < N, Integrable (M i) μ := by
  let x : Fin N → ℝ := fun j => 1 / (((j : ℕ) + 1 : ℕ) : ℝ)
  have hinj : Function.Injective x := by
    intro j k hjk
    simp only [x, one_div, _root_.inv_inj, Nat.cast_inj] at hjk
    exact Fin.ext (by omega)
  have hdet : IsUnit (Matrix.vandermonde x).det := by
    rw [isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
    exact hinj
  let F : Y → Fin N → ℝ := fun y j => ∑ i ∈ Finset.range N, x j ^ i * M i y
  have hval : ∀ y, F y = Matrix.vandermonde x *ᵥ fun i : Fin N => M i y := by
    intro y
    funext j
    simp only [F, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply]
    exact (Fin.sum_univ_eq_sum_range (fun i => x j ^ i * M i y) N).symm
  have hinv : ∀ y, (fun i : Fin N => M i y) = (Matrix.vandermonde x)⁻¹ *ᵥ F y := by
    intro y
    rw [hval, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  intro i hi
  have hM : M i = fun y => ∑ j : Fin N, (Matrix.vandermonde x)⁻¹ ⟨i, hi⟩ j * F y j := by
    funext y
    have := congrFun (hinv y) ⟨i, hi⟩
    simpa only [Matrix.mulVec, dotProduct] using this
  rw [hM]
  exact integrable_finset_sum _ fun j _ => (h j).const_mul _
end GroundTheory.Heights₂.Heights.LowerBoundFree.PtsPencil
