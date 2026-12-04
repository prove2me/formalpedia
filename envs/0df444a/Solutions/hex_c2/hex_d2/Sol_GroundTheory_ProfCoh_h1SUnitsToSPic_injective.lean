-- Prove2me | solution 1 for GroundTheory.ProfCoh.h1SUnitsToSPic_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:24:00.525668+00:00
-- url     : https://prove2.me/submissions/fd0f1eff-8ef7-4e83-8eec-db54ded0df69

import Mathlib
import Definitions.hex_db.hex_c6.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SDivisor
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_57.hex_27.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd
import Definitions.hex_19.hex_73.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SInvariantToInvariantsEqZeroIff
import Theorems.hex_cc.hex_5a.Thm_GroundTheory_ProfCoh_h1SUnitsToSPic_apply
import Theorems.hex_d6.hex_10.Thm_GroundTheory_ProfCoh_divAbove_algebraMap
import Theorems.hex_46.hex_0a.Thm_GroundTheory_ProfCoh_mem_sUnitsMax_of_divAbove_eq_zero
import Theorems.hex_bb.hex_6b.Thm_GroundTheory_ProfCoh_sPicMk_eq_zero_iff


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
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum CategoryTheory
universe u
variable {F Ω : Type u} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
variable (S : Set (HeightOneSpectrum (𝓞 F)))
namespace GroundTheory.ProfCoh
theorem _root_.solution : Function.Injective (h1SUnitsToSPic (Ω := Ω) S) := by
  refine (injective_iff_map_eq_zero _).2 fun h hh => ?_
  obtain ⟨q, rfl⟩ := invariantsToH1_surjective (Ω := Ω) S h
  obtain ⟨x, rfl⟩ := sInvariantToInvariants_surjective (Ω := Ω) S q
  rw [h1SUnitsToSPic_apply, sPicMk_eq_zero_iff] at hh
  obtain ⟨a, ha⟩ := hh
  let y : Additive (sInvariantSubgroup Ω S) :=
    Additive.ofMul ⟨_, map_algebraMap_mem_sInvariantSubgroup (Ω := Ω) S a⟩
  have hxy : divAbove S (x - y) = 0 := by
    rw [map_sub, divAbove_algebraMap, ha, sub_self]
  have hmem := mem_sUnitsMax_of_divAbove_eq_zero S (x := Additive.toMul (x - y)) hxy
  have h0 : sInvariantToInvariants S (x - y) = 0 := (sInvariantToInvariants_eq_zero_iff S _).2 hmem
  rw [map_sub, sub_eq_zero] at h0
  rw [h0]
  exact (invariantsToH1_eq_zero_iff S _).2 ⟨a, rfl⟩
end GroundTheory.ProfCoh
