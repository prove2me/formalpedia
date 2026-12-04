-- Prove2me | solution 1 for GroundTheory.ProfCoh.mem_placesOver_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T21:22:51.135511+00:00
-- url     : https://prove2.me/submissions/119a8276-b589-4c4e-a2fa-447bd317d515

import Mathlib
import Definitions.hex_f1.hex_db.Def_GroundTheory_GlobalFields_SUnits
import Definitions.hex_c5.hex_72.Def_GroundTheory_GlobalFields_KummerTheory_Unramified
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Definitions.hex_d1.hex_84.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SUnitsDefs
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_01.hex_56.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SUnits
import Theorems.hex_22.hex_91.Thm_GroundTheory_ProfCoh_liesOver_iff_eq_underPlace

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
variable {F : Type u} [Field F] [NumberField F] {L : Type u} [Field L] [NumberField L] [Algebra F L]
variable (S : Set (HeightOneSpectrum (𝓞 F)))
variable {S}
omit [NumberField F] [NumberField L]
namespace GroundTheory.ProfCoh
theorem _root_.solution {w : HeightOneSpectrum (𝓞 L)} :
    w ∈ placesOver S ↔ underPlace w ∈ S := by
  constructor
  · rintro ⟨v, hv, hwv⟩
    rwa [← liesOver_iff_eq_underPlace.1 hwv]
  · intro h
    exact ⟨_, h, inferInstance⟩
end GroundTheory.ProfCoh
