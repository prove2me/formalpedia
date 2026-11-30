-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TorusSat.exists_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:44:17.966942+00:00
-- url     : https://prove2.me/submissions/b7d56614-003c-43c8-98ef-815012ad1fd5

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_fa.hex_fc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLieLieModel
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_3a.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueSemilinear
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_b4.hex_af.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemMaxSmulTopIff
import Definitions.hex_fa.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteProjectiveStatement
import Definitions.hex_91.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCocharacterLieModelStatement
import Definitions.hex_47.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusInjectiveLieMapStatement
import Definitions.hex_cf.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusEmbeddingLieInjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TorusSat
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
namespace GlobalTheory.CompanionTheory.Ar.TorusSat
theorem _root_.solution {R X : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [AddCommGroup X] {π : R}
    (hπ : Irreducible π) (δ : X →+ R) (h : ∀ χ, IsLocalRing.residue R (δ χ) = 0) :
    ∃ δ' : X →+ R, δ = π • δ' := by
  have hd : ∀ χ, ∃ r, δ χ = π * r := fun χ => by
    have hm : δ χ ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.residue_eq_zero_iff _).mp (h χ)
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ] at hm
    exact Ideal.mem_span_singleton'.mp hm |>.imp fun r hr => by rw [← hr, mul_comm]
  choose f hf using hd
  refine ⟨AddMonoidHom.mk' f fun a b => ?_, ?_⟩
  · apply mul_left_cancel₀ hπ.ne_zero
    rw [mul_add, ← hf, ← hf, ← hf, map_add]
  · ext χ
    simp [hf]
end GlobalTheory.CompanionTheory.Ar.TorusSat
