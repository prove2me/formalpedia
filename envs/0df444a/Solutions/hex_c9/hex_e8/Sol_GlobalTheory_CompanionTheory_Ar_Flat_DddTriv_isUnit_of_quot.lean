-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.DddTriv.isUnit_of_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:16:50.612676+00:00
-- url     : https://prove2.me/submissions/24e1074b-90e5-431f-abac-6e0096514744

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_f3.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLineLatticeVectorBundleStatement
import Definitions.hex_ed.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DetFromColsFrameChange
import Definitions.hex_a0.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FromRowsMulFromColsSplit
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AlternatingMapSumSmulEqDetSmul
import Definitions.hex_d4.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLineLatticeTrivialMod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DddTriv
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat Matrix
variable {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.Flat.DddTriv
theorem _root_.solution {R : Type} [CommRing R] [IsLocalRing R] {π d : R} (hπ : ¬ IsUnit π)
    (h : IsUnit (Ideal.Quotient.mk (Ideal.span {π}) d)) : IsUnit d := by
  by_contra hd
  obtain ⟨u, hu⟩ := h.exists_right_inv
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span {π})), Ideal.Quotient.eq,
    Ideal.mem_span_singleton'] at hu
  obtain ⟨c, hc⟩ := hu
  have h1 : d * u ∈ IsLocalRing.maximalIdeal R :=
    Ideal.mul_mem_right _ _ ((IsLocalRing.mem_maximalIdeal _).2 hd)
  have h2 : c * π ∈ IsLocalRing.maximalIdeal R :=
    Ideal.mul_mem_left _ _ ((IsLocalRing.mem_maximalIdeal _).2 hπ)
  have h3 : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
    have : (1 : R) = d * u - c * π := by rw [hc]; ring
    rw [this]
    exact sub_mem h1 h2
  exact (IsLocalRing.mem_maximalIdeal _).1 h3 isUnit_one
end GlobalTheory.CompanionTheory.Ar.Flat.DddTriv
