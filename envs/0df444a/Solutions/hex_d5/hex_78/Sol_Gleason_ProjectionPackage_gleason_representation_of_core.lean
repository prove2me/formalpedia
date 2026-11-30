-- Prove2me | solution 1 for Gleason.ProjectionPackage.gleason_representation_of_core
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:01:28.853055+00:00
-- url     : https://prove2.me/submissions/0b1575e3-d4ff-4774-84cb-9e58434d5925

module
public import Definitions.hex_0f.hex_20.Def_GleasonFinite_Gleason_FrameFunction
public import Definitions.hex_2b.hex_e6.Def_GleasonFinite_Gleason_Reduction
public import Theorems.hex_d7.hex_45.Thm_Gleason_ProjectionPackage_existsUnique_density_of_frame_quadratic
public import Theorems.hex_b8.hex_f5.Thm_Gleason_ProjectionPackage_exists_isHermitian_of_isRealPlaneRegular
public import Theorems.hex_1e.hex_96.Thm_Gleason_ProjectionPackage_isFrameFunction_realRestrict
public import Theorems.hex_58.hex_15.Thm_Gleason_ProjectionPackage_isRealPlaneRegular_of_triples
public import Theorems.hex_f3.hex_6a.Thm_Gleason_ProjectionPackage_realRestrict_nonneg


set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexOrder
open Gleason
variable {N : ℕ}
namespace Gleason
namespace ProjectionPackage
theorem _root_.solution (hcore : CoreLemma) (hN : 3 ≤ N)
    (OP : ProjectionPackage N) :
    ∃! ρ : Matrix (Fin N) (Fin N) ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧
      ∀ P, IsStarProjection P → OP.p P = ((ρ * P).trace).re := by
  have hreg : IsRealPlaneRegular OP.frame :=
    OP.isRealPlaneRegular_of_triples hN fun e he =>
      hcore (OP.realRestrict e) _ (OP.isFrameFunction_realRestrict he)
        fun x hx => OP.realRestrict_nonneg he hx
  obtain ⟨A, hA, hf⟩ := OP.exists_isHermitian_of_isRealPlaneRegular hreg
  exact OP.existsUnique_density_of_frame_quadratic hA hf
end ProjectionPackage
end Gleason
