-- Prove2me | solution 1 for GroundTheory.ProfCoh.isIntegral_integer_iff_placesOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:19:41.583886+00:00
-- url     : https://prove2.me/submissions/fa8499ca-c134-4ab3-b0eb-8a6cc62000cc

import Mathlib
import Definitions.hex_db.hex_c6.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SDivisor
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_57.hex_27.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd
import Definitions.hex_19.hex_73.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SInvariantToInvariantsEqZeroIff
import Theorems.hex_ac.hex_43.Thm_GroundTheory_ProfCoh_IsUnramifiedOutside_map
import Theorems.hex_29.hex_7e.Thm_GroundTheory_ProfCoh_isIntegral_integer_of_valuation_le_one
import Theorems.hex_6b.hex_d6.Thm_GroundTheory_ProfCoh_valuation_algebraMap_integer_le_one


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
variable {F L E : Type u} [Field F] [NumberField F] [Field L] [NumberField L] [Field E]
  [Algebra F L] [Algebra F E] [Algebra L E] [IsScalarTower F L E]
variable (S : Set (HeightOneSpectrum (𝓞 F)))
namespace GroundTheory.ProfCoh
theorem _root_.solution (x : E) :
    IsIntegral (S.integer F) x ↔
      IsIntegral ((placesOver S : Set (HeightOneSpectrum (𝓞 L))).integer L) x := by
  constructor
  · intro hx
    let f : S.integer F →+* (placesOver S : Set (HeightOneSpectrum (𝓞 L))).integer L :=
      ((algebraMap F L).comp (S.integer F).val.toRingHom).codRestrict _
        fun r w hw => valuation_algebraMap_integer_le_one S hw r
    exact IsIntegral.map_of_comp_eq f (RingHom.id E) (by
      ext r
      exact (IsScalarTower.algebraMap_apply F L E (r : F)).symm) hx
  · intro hx
    let C := integralClosure (S.integer F) E
    let f : (placesOver S : Set (HeightOneSpectrum (𝓞 L))).integer L →+* C :=
      ((algebraMap L E).comp
        ((placesOver S : Set (HeightOneSpectrum (𝓞 L))).integer L).val.toRingHom).codRestrict
        C.toSubring fun c => by
          have hc : IsIntegral (S.integer F) (c : L) :=
            isIntegral_integer_of_valuation_le_one S fun w hw => c.2 w hw
          exact hc.map ((IsScalarTower.toAlgHom F L E).restrictScalars (S.integer F))
    have hxC : IsIntegral C (RingHom.id E x) := IsIntegral.map_of_comp_eq f (RingHom.id E)
      (by ext c; rfl) hx
    have hmem : x ∈ integralClosure C E := hxC
    rw [integralClosure_idem, Algebra.mem_bot] at hmem
    obtain ⟨c, rfl⟩ := hmem
    exact c.2
end GroundTheory.ProfCoh
