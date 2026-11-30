-- Prove2me | Theorems.hex_2a.hex_81.Thm_GroundTheory_ProfCoh_exists_mem_sIdelesSubmodule
-- name    : GroundTheory.ProfCoh.exists_mem_sIdelesSubmodule
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:00:14.024947+00:00
-- url     : https://prove2.me/theorems/2a813f82-d52b-5c57-a460-8a472ab9cc23
-- title:
--   Prof Coh: exists mem s Ideles Submodule
-- statement:
--   The Prof Coh construction uses the exists mem s Ideles Submodule property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleCohomology/ExistsSIdelesCohomologyEqZero.lean#L41-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleCohomology/ExistsSIdelesCohomologyEqZero.lean#L41-L49

import Mathlib
import Definitions.hex_f2.hex_11.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Galois
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_74.hex_30.Def_GroundTheory_ProfiniteCohomology_ColimitUnion
import Definitions.hex_32.hex_f8.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_ExistsSIdelesCohomologyEqZero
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
open CategoryTheory IsDedekindDomain NumberField GroundTheory.Global GroundTheory.Global.IdeleGroup
  GroundTheory.Global.AdeleBaseChange
variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
omit [NumberField K]

theorem GroundTheory.ProfCoh.exists_mem_sIdelesSubmodule (a : ideleRep K L) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), a ∈ sIdelesSubmodule K L S := by sorry
