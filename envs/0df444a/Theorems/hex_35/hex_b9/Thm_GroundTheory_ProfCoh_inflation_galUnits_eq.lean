-- Prove2me | Theorems.hex_35.hex_b9.Thm_GroundTheory_ProfCoh_inflation_galUnits_eq
-- name    : GroundTheory.ProfCoh.inflation_galUnits_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:05:07.226229+00:00
-- url     : https://prove2.me/theorems/35b95a48-5ff5-56ec-bcae-71e22e15d88b
-- title:
--   Prof Coh: inflation gal Units eq
-- statement:
--   The Prof Coh construction uses the inflation gal Units eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GaloisCohomology/Brauer.lean#L31-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GaloisCohomology/Brauer.lean#L31-L54

import Mathlib
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_69.hex_f3.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_UnitsInflationCochainsFHomApply
import Definitions.hex_57.hex_27.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd
import Definitions.hex_1f.hex_35.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Brauer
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
open CategoryTheory groupCohomology IntermediateField
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [IsGalois K L]

theorem GroundTheory.ProfCoh.inflation_galUnits_eq (U : OpenNormalSubgroup Gal(L/K)) (n : ℕ) :
    inflation (galUnits.{u} K L) U n =
      (groupCohomologyQuotientGalUnitsIso U n).hom ≫
        unitsInflation (fixedField (U : Subgroup Gal(L/K))) n := by sorry
