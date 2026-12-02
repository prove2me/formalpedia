-- Prove2me | solution 1 for UnitaryProducts.PaperProof.gap_projection_probability
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:18:49.408727+00:00
-- url     : https://prove2.me/submissions/2e55284b-675b-47a1-8d50-a84224d8283d

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_9c.hex_25.Def_UnitaryProducts_PaperProof_GapAdapted

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Real Set Matrix MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin (d + 1)) (𝕜 := ℂ)
namespace UnitaryProducts.PaperProof
theorem _root_.solution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {Q : E →L[ℂ] E}
    (hQ : IsStarProjection Q) (v : E) :
    ‖(1 - Q) v‖ ^ 2 = ‖v‖ ^ 2 - ‖Q v‖ ^ 2 := by
  obtain ⟨K, hK, rfl⟩ := isStarProjection_iff_eq_starProjection.mp hQ
  letI := hK
  have h := Submodule.norm_sq_eq_add_norm_sq_starProjection v K
  rw [Submodule.starProjection_orthogonal'] at h
  linarith
end UnitaryProducts.PaperProof
