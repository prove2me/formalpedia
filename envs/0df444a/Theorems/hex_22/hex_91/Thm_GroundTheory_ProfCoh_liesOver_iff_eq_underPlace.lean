-- Prove2me | Theorems.hex_22.hex_91.Thm_GroundTheory_ProfCoh_liesOver_iff_eq_underPlace
-- name    : GroundTheory.ProfCoh.liesOver_iff_eq_underPlace
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:03:03.83755+00:00
-- url     : https://prove2.me/theorems/2291d3ae-ff2d-5a7e-8bfb-7d3b2e5e3fdd
-- title:
--   Prof Coh: lies Over iff eq under Place
-- statement:
--   The Prof Coh construction uses the lies Over iff eq under Place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/SUnits.lean#L53-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/SUnits.lean#L53-L55

import Mathlib
import Definitions.hex_f1.hex_db.Def_GroundTheory_GlobalFields_SUnits
import Definitions.hex_c5.hex_72.Def_GroundTheory_GlobalFields_KummerTheory_Unramified
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Definitions.hex_d1.hex_84.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SUnitsDefs
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_01.hex_56.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SUnits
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
omit [NumberField F] [NumberField L]

theorem GroundTheory.ProfCoh.liesOver_iff_eq_underPlace {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} :
    w.asIdeal.LiesOver v.asIdeal ↔ v = underPlace w := by sorry
