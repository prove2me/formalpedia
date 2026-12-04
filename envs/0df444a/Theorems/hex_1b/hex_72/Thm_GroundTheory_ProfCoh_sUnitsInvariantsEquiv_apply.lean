-- Prove2me | Theorems.hex_1b.hex_72.Thm_GroundTheory_ProfCoh_sUnitsInvariantsEquiv_apply
-- name    : GroundTheory.ProfCoh.sUnitsInvariantsEquiv_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:01:23.414887+00:00
-- url     : https://prove2.me/theorems/1b72f103-942f-5e2e-9360-5414b62ee6c0
-- title:
--   Prof Coh: s Units Invariants Equiv apply
-- statement:
--   The Prof Coh construction uses the s Units Invariants Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/SUnits.lean#L249-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/SUnits.lean#L249-L251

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
variable {F : Type u} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
variable (E : Type u) [Field E] [Algebra F E]

theorem GroundTheory.ProfCoh.sUnitsInvariantsEquiv_apply [IsGalois F E] (a : Additive (S.unit F)) :
    sUnitsInvariantsEquiv S E a = sUnitsToInvariants S E a := by sorry

attribute [defeq] GroundTheory.ProfCoh.sUnitsInvariantsEquiv_apply
