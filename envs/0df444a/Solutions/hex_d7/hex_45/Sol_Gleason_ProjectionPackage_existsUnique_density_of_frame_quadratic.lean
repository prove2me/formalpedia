-- Prove2me | solution 1 for Gleason.ProjectionPackage.existsUnique_density_of_frame_quadratic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:19:07.859097+00:00
-- url     : https://prove2.me/submissions/ef67b843-c2af-449f-b681-54974d5b8470

module
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Theorems.hex_bb.hex_30.Thm_Gleason_quadraticForm_on_sphere_to_density
public import Theorems.hex_71.hex_3b.Thm_Gleason_ProjectionPackage_p_eq_re_trace
public import Theorems.hex_50.hex_4c.Thm_Gleason_ProjectionPackage_frame_nonneg
public import Theorems.hex_29.hex_8a.Thm_Gleason_ProjectionPackage_sum_frame_orthonormalBasis
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
public import Theorems.hex_6b.hex_92.Thm_Gleason_isStarProjection_rankOne
public import Theorems.hex_f5.hex_31.Thm_Gleason_trace_mul_vecMulVec
attribute [local simp] Gleason.colMatrix_apply



set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
open Gleason.ProjectionPackage
variable (OP : ProjectionPackage N)
namespace Gleason.ProjectionPackage
theorem _root_.solution {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian)
    (hf : ∀ v, ‖v‖ = 1 → OP.frame v = (star (⇑v) ⬝ᵥ (A *ᵥ ⇑v)).re) :
    ∃! ρ : Matrix (Fin N) (Fin N) ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧
      ∀ P, IsStarProjection P → OP.p P = ((ρ * P).trace).re := by
  have hsingle : ∀ i : Fin N, ‖EuclideanSpace.single i (1 : ℂ)‖ = 1 := fun i => by
    rw [PiLp.norm_single]; exact norm_one
  obtain ⟨hpsd, htr, huniq⟩ := quadraticForm_on_sphere_to_density hA hf
    (fun v hv => OP.frame_nonneg hv)
    (by
      have h := OP.sum_frame_orthonormalBasis (EuclideanSpace.basisFun (Fin N) ℂ)
      simpa [EuclideanSpace.basisFun_apply] using h)
  refine ⟨A, ⟨hpsd, htr, fun P hP => OP.p_eq_re_trace hf hP⟩, ?_⟩
  rintro ρ ⟨hρ, -, hρp⟩
  refine huniq ρ hρ.isHermitian fun v hv => ?_
  rw [frame, hρp _ (isStarProjection_rankOne hv), rankOne, trace_mul_vecMulVec]
end Gleason.ProjectionPackage
