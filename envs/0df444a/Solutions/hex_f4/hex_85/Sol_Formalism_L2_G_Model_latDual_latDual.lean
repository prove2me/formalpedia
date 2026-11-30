-- Prove2me | solution 1 for Formalism.L2.G.Model.latDual_latDual
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T06:52:59.330445+00:00
-- url     : https://prove2.me/submissions/bc4a8ae8-4e5e-481a-b5cc-6a118e116308

import Definitions.hex_e4.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_ElementaryDivisorBasis
import Definitions.hex_78.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideEdge
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgePlane
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Matrix
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems Formalism.MainNotions.Pf14

section
variable {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq] {k : ℕ}

theorem aux_invT (g : Matrix (Fin k) (Fin k) Qq) (hg : IsUnit g.det) : (((g⁻¹).transpose)⁻¹).transpose = g := by
  rw [← Matrix.transpose_nonsing_inv, Matrix.nonsing_inv_nonsing_inv g hg, Matrix.transpose_transpose]

theorem aux_mem_colSpan (g : Matrix (Fin k) (Fin k) Qq) (x : Fin k → Qq) :
    x ∈ colSpan W g ↔ ∃ c : Fin k → W, g *ᵥ (fun i => algebraMap W Qq (c i)) = x := by
  unfold colSpan
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine exists_congr (fun c => ?_)
  have : ∑ i, c i • (fun j => g j i) = g *ᵥ (fun i => algebraMap W Qq (c i)) := by
    funext j
    rw [Finset.sum_apply]
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Algebra.smul_def]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  rw [this]

theorem aux_latDual (g : Matrix (Fin k) (Fin k) Qq) (hg : IsUnit g.det) :
    latDual (colSpan W g) = colSpan W (g⁻¹).transpose := by
  have hgt : IsUnit (g.transpose).det := by rwa [Matrix.det_transpose]
  apply le_antisymm
  · intro x hx
    rw [aux_mem_colSpan]
    have hcol : ∀ j : Fin k, ∃ a : W, algebraMap W Qq a = (g.transpose *ᵥ x) j := by
      intro j
      have hy : (fun i => g i j) ∈ colSpan W g := Submodule.subset_span ⟨j, rfl⟩
      obtain ⟨a, ha⟩ := hx _ hy
      refine ⟨a, ha.trans ?_⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    choose a ha using hcol
    refine ⟨a, ?_⟩
    have e : (fun i => algebraMap W Qq (a i)) = g.transpose *ᵥ x := funext ha
    rw [e, Matrix.mulVec_mulVec, Matrix.transpose_nonsing_inv, Matrix.nonsing_inv_mul _ hgt, Matrix.one_mulVec]
  · intro x hx y hy
    rw [aux_mem_colSpan] at hx hy
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨d, rfl⟩ := hy
    refine ⟨∑ i, c i * d i, ?_⟩
    have key : ∑ i, ((g⁻¹).transpose *ᵥ (fun i => algebraMap W Qq (c i))) i * (g *ᵥ fun i => algebraMap W Qq (d i)) i
        = (fun i => algebraMap W Qq (c i)) ⬝ᵥ (fun i => algebraMap W Qq (d i)) := by
      change ((g⁻¹).transpose *ᵥ (fun i => algebraMap W Qq (c i))) ⬝ᵥ (g *ᵥ fun i => algebraMap W Qq (d i)) = _
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul g hg, Matrix.one_mulVec]
    rw [key]
    simp only [dotProduct, map_sum, map_mul]

theorem aux_det_invT (g : Matrix (Fin k) (Fin k) Qq) (hg : IsUnit g.det) : IsUnit ((g⁻¹).transpose).det := by
  rw [Matrix.det_transpose]
  exact g.isUnit_nonsing_inv_det hg
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems Formalism.MainNotions.Pf14
variable {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq] {k : ℕ}
theorem _root_.solution (L : Submodule W (Fin k → Qq)) (hL : IsLattice W L) : latDual (latDual L) = L  := by
  obtain ⟨g, hg, rfl⟩ := hL
  rw [aux_latDual g hg, aux_latDual _ (aux_det_invT g hg), aux_invT g hg]

