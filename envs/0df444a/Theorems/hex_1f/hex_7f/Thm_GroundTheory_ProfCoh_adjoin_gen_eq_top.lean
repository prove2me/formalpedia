-- Prove2me | Theorems.hex_1f.hex_7f.Thm_GroundTheory_ProfCoh_adjoin_gen_eq_top
-- name    : GroundTheory.ProfCoh.adjoin_gen_eq_top
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:37:06.617345+00:00
-- url     : https://prove2.me/theorems/1f7fdcf3-d85c-5a3f-a48e-8c4592793fd7
-- title:
--   Prof Coh: adjoin gen eq top
-- statement:
--   The Prof Coh construction uses the adjoin gen eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/SUnits.lean#L309-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/SUnits.lean#L309-L314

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
variable {F : Type u} [Field F] [NumberField F] {Ω : Type u} [Field Ω] [Algebra F Ω]
variable (S : Set (HeightOneSpectrum (𝓞 F)))

theorem GroundTheory.ProfCoh.adjoin_gen_eq_top (L : Type u) [Field L] [Algebra L Ω] (α : Ω) :
    IntermediateField.adjoin L {IntermediateField.AdjoinSimple.gen L α} = ⊤ := by sorry
