-- Prove2me | Theorems.hex_07.hex_88.Thm_GroundTheory_ProfCoh_galRestrictOfLE_restrictNormalHom
-- name    : GroundTheory.ProfCoh.galRestrictOfLE_restrictNormalHom
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:22:13.250964+00:00
-- url     : https://prove2.me/theorems/0788c4ca-59d3-57ba-a1b5-d3df0740cd01
-- title:
--   Prof Coh: gal Restrict Of LE restrict Normal Hom
-- statement:
--   The Prof Coh construction uses the gal Restrict Of LE restrict Normal Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GaloisCohomology/BrauerInflation.lean#L132-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GaloisCohomology/BrauerInflation.lean#L132-L136

import Mathlib
import Definitions.hex_f3.hex_e4.Def_GroundTheory_TateCohomology_InfRes
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_1f.hex_35.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Brauer
import Definitions.hex_57.hex_27.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd
import Definitions.hex_d1.hex_2e.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_BrauerInflationDefs
import Definitions.hex_77.hex_ec.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_BrauerInflation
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
open CategoryTheory Limits groupCohomology IntermediateField
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] {E F : IntermediateField K L}
  (h : E ≤ F)

theorem GroundTheory.ProfCoh.galRestrictOfLE_restrictNormalHom [Normal K E] [Normal K F] (σ : Gal(L/K)) :
    galRestrictOfLE h (AlgEquiv.restrictNormalHom F σ) = AlgEquiv.restrictNormalHom E σ := by sorry
