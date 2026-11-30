-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.CPoint.FlatEig.mem_span_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:24:14.623132+00:00
-- url     : https://prove2.me/submissions/31920dc5-1712-4b27-bdbf-9109a47edc80

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_5f.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeAt
import Definitions.hex_d0.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FractionFieldEigenBasisDescends

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.Ar.Flat.CPoint
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.CPoint GlobalTheory.CompanionTheory.Ar.Flat.CPoint.FlatEig
namespace GlobalTheory.CompanionTheory.Ar.Flat.CPoint.FlatEig
theorem _root_.solution {V K : Type} [CommRing V] [IsDomain V] [Field K] [Algebra V K]
    [IsFractionRing V K] {g n : ℕ} (W : Submodule K (Fin g → K)) (b : Fin n → Fin g → K)
    (hsp : Submodule.span V (Set.range b) = stdLat V K g ⊓ W.restrictScalars V) {u : Fin g → K}
    (hu : u ∈ W) : u ∈ Submodule.span K (Set.range b) := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors V)
    (Finset.univ : Finset (Fin g)) u
  have hd0 : algebraMap V K (d : V) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2
  have hdu : algebraMap V K (d : V) • u ∈ Submodule.span V (Set.range b) := by
    rw [hsp]
    refine Submodule.mem_inf.2 ⟨?_, W.smul_mem _ hu⟩
    show ∀ k, (algebraMap V K (d : V) • u) k ∈ (algebraMap V K).range
    intro k
    obtain ⟨y, hy⟩ := hd k (Finset.mem_univ k)
    refine RingHom.mem_range.2 ⟨y, ?_⟩
    rw [hy, Pi.smul_apply, smul_eq_mul, Algebra.smul_def]
  have hK : algebraMap V K (d : V) • u ∈ Submodule.span K (Set.range b) :=
    Submodule.span_le_restrictScalars V K _ hdu
  have h2 := Submodule.smul_mem _ (algebraMap V K (d : V))⁻¹ hK
  rwa [smul_smul, inv_mul_cancel₀ hd0, one_smul] at h2
end GlobalTheory.CompanionTheory.Ar.Flat.CPoint.FlatEig
