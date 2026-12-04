-- Prove2me | solution 1 for GroundTheory.PAdicHodge.SenTateChar.artinImage_add_eq_map_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:43:17.939324+00:00
-- url     : https://prove2.me/submissions/530284e7-cf66-4adb-9074-2ba3b9ec395f

import Mathlib
import Definitions.hex_f3.hex_29.Def_GroundTheory_LocalFields_ConductorMatch
import Definitions.hex_72.hex_f2.Def_GroundTheory_PAdicHodge_FieldOfNormsCyclBase
import Definitions.hex_b1.hex_e4.Def_GroundTheory_PAdicHodge_FieldOfNormsRam
import Definitions.hex_40.hex_4b.Def_GroundTheory_PAdicHodge_SenTateCharUnits
import Definitions.hex_83.hex_46.Def_GroundTheory_PAdicHodge_SenTateCharTower
import Theorems.hex_d1.hex_1f.Thm_GroundTheory_PAdicHodge_SenTateChar_eq_one_of_mem_fixingSubgroup_maximalAbelianExtension
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map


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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.SenTateChar
open CyclNorms GroundTheory.LocalField ValuativeRel
variable {p : ℕ} [hp : Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {K} (η : Gal(PadicAlgCl p/K) →* ℤ_[p]ˣ)
variable {η}
variable (η)
variable {η}
variable (K) [FiniteDimensional ℚ_[p] K]
variable {K}
namespace GroundTheory.PAdicHodge.SenTateChar
theorem _root_.solution (hη : Continuous η) {n e : ℕ}
    (h : (unitFiltrationUnits K n).map (powMonoidHom p) = unitFiltrationUnits K (n + e)) :
    artinImage K η (n + e) = (artinImage K η n).map (powMonoidHom p) := by
  set Lab := maximalAbelianExtension K (PadicAlgCl p)
  ext a
  constructor
  · rintro ⟨ρ, ⟨u, hu, hu'⟩, rfl⟩
    rw [← h] at hu
    obtain ⟨w, hw, rfl⟩ := hu
    obtain ⟨ρw, hρw⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := Lab)
      (E := PadicAlgCl p) (localArtinMap K (PadicAlgCl p) w)
    refine ⟨η ρw, ⟨ρw, ⟨w, hw, hρw.symm⟩, rfl⟩, ?_⟩
    have hfix : ρ⁻¹ * ρw ^ p ∈ Lab.fixingSubgroup := by
      rw [← Lab.restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, map_inv, map_pow, hρw, ← hu',
        powMonoidHom_apply, map_pow, inv_mul_cancel]
    have h1 := eq_one_of_mem_fixingSubgroup_maximalAbelianExtension hη hfix
    rw [map_mul, map_inv, inv_mul_eq_one, map_pow] at h1
    rw [powMonoidHom_apply, h1]
  · rintro ⟨b, ⟨ρ, ⟨w, hw, hw'⟩, rfl⟩, rfl⟩
    refine ⟨ρ ^ p, ⟨w ^ p, ?_, ?_⟩, ?_⟩
    · rw [← h]; exact ⟨w, hw, rfl⟩
    · rw [map_pow, map_pow, hw']
    · rw [map_pow, powMonoidHom_apply]
end GroundTheory.PAdicHodge.SenTateChar
