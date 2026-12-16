-- Prove2me | solution 1 for GlobalTheory.ShFam.PinPlace.mem_mul_iff
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T17:26:39.127471+00:00
-- url     : https://prove2.me/submissions/2f683081-c93f-4e5d-8118-f7f4bf6a239c

import Mathlib
import Definitions.hex_f8.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AmpleOnAbelianBase
import Definitions.hex_04.hex_c4.Def_Formalism_LocalToGlobal_LatticeGeometry_GeoTiedP
import Definitions.hex_2d.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffZeroEqZeroIff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Geo GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.PinPlace
theorem _root_.solution {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] {ϖ : R} (hϖ : Irreducible ϖ) (y : K) :
    (∃ a : R, y = algebraMap R K (ϖ * a)) ↔ y = 0 ∨ y⁻¹ ∉ (algebraMap R K).range := by
  classical
  constructor
  · rintro ⟨a, rfl⟩
    by_cases h0 : algebraMap R K (ϖ * a) = 0
    · exact Or.inl h0
    right
    rintro ⟨r, hr⟩
    have h1 : algebraMap R K (ϖ * a * r) = 1 := by rw [map_mul, hr, mul_inv_cancel₀ h0]
    have h2 : ϖ * a * r = 1 := (IsFractionRing.injective R K) (by rw [h1, map_one])
    exact hϖ.not_isUnit (isUnit_iff_exists_inv.mpr ⟨a * r, by rw [← mul_assoc, h2]⟩)
  · rintro (h | h)
    · exact ⟨0, by simp [h]⟩
    · rcases ValuationRing.isInteger_or_isInteger R y with ⟨b, hb⟩ | ⟨b, hb⟩
      · have hbm : b ∈ IsLocalRing.maximalIdeal R := by
          by_contra hbm
          have hu : IsUnit b := by
            by_contra hu; exact hbm ((IsLocalRing.mem_maximalIdeal b).mpr hu)
          apply h
          refine ⟨((hu.unit⁻¹ : Rˣ) : R), ?_⟩
          rw [← hb]
          apply eq_inv_of_mul_eq_one_left
          rw [← map_mul, IsUnit.val_inv_mul, map_one]
        rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ, Ideal.mem_span_singleton'] at hbm
        obtain ⟨a, ha⟩ := hbm
        exact ⟨a, by rw [← hb, ← ha, mul_comm]⟩
      · exact absurd ⟨b, hb⟩ h
