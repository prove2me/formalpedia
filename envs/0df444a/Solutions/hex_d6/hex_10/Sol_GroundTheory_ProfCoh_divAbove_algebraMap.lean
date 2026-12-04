-- Prove2me | solution 1 for GroundTheory.ProfCoh.divAbove_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:04:35.462753+00:00
-- url     : https://prove2.me/submissions/e8fab4df-2534-4400-885e-36d1248dd5a8

import Mathlib
import Definitions.hex_01.hex_56.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SUnits
import Definitions.hex_de.hex_c5.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SPicDefs
import Definitions.hex_d6.hex_20.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ValuationTransport
import Definitions.hex_db.hex_c6.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SDivisor
import Theorems.hex_bf.hex_ff.Thm_GroundTheory_ProfCoh_divAbove_apply
import Theorems.hex_ac.hex_43.Thm_GroundTheory_ProfCoh_IsUnramifiedOutside_map
import Theorems.hex_80.hex_2c.Thm_GroundTheory_ProfCoh_divS_apply
import Theorems.hex_a1.hex_b4.Thm_GroundTheory_ProfCoh_isUnramifiedOutside_iff_le_maxUnramifiedOutside
import Theorems.hex_22.hex_91.Thm_GroundTheory_ProfCoh_liesOver_iff_eq_underPlace
import Theorems.hex_43.hex_f0.Thm_GroundTheory_ProfCoh_valuation_algebraMap_of_isUnramifiedAt
import Theorems.hex_5c.hex_7e.Thm_GroundTheory_ProfCoh_valuation_eq_exp_neg_ordAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped Pointwise
universe u
variable {F Ω : Type u} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
variable (S : Set (HeightOneSpectrum (𝓞 F)))
namespace GroundTheory.ProfCoh
theorem _root_.solution (a : Fˣ) :
    divAbove S (Additive.ofMul ⟨_, map_algebraMap_mem_sInvariantSubgroup (Ω := Ω) S a⟩) =
      divS S (Additive.ofMul a) := by
  ext v
  rw [divAbove_apply, divS_apply]
  refine ordAbove_eq_of_isOrdAbove S v.2 (map_algebraMap_mem_sInvariantSubgroup (Ω := Ω) S a) ?_
  obtain ⟨E, hE, hEle, hxE⟩ := exists_numberField_mem (Ω := Ω) S
    (Units.map (algebraMap F (maxUnramifiedOutside F Ω S) : F →* _) a)
  obtain ⟨w, hw⟩ := exists_underPlace_eq (L := E) v.1
  have hEf := finiteDimensional_of_numberField E
  refine ⟨E, hEf, hEle, hxE, w, hw, ?_⟩
  have hE : IsUnramifiedOutside S E := (isUnramifiedOutside_iff_le_maxUnramifiedOutside S).2 hEle
  have : w.asIdeal.LiesOver v.1.asIdeal := liesOver_iff_eq_underPlace.2 hw.symm
  have : Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal := hE v.1 v.2 w.asIdeal inferInstance this
  have he : (⟨_, hxE⟩ : E) = algebraMap F E (a : F) := rfl
  rw [he, valuation_algebraMap_of_isUnramifiedAt v.1 w, valuation_eq_exp_neg_ordAt]
  rfl
end GroundTheory.ProfCoh
