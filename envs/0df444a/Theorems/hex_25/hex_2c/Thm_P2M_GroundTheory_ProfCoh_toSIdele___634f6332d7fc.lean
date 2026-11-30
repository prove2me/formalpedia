-- Prove2me | Theorems.hex_25.hex_2c.Thm_P2M_GroundTheory_ProfCoh_toSIdele___634f6332d7fc
-- name    : P2M_GroundTheory_ProfCoh_toSIdele___634f6332d7fc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:01:19.295563+00:00
-- url     : https://prove2.me/theorems/252ce2c6-566f-5848-8507-725bf4fb943b
-- title:
--   P2 M Ground Theory Prof Coh to SIdele   634f6332d7fc: P2 M Ground Theory Prof Coh to SIdele   634f6332d7fc
-- statement:
--   The P2 M Ground Theory Prof Coh to SIdele   634f6332d7fc construction uses the P2 M Ground Theory Prof Coh to SIdele   634f6332d7fc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleCohomology/SDecomposition.lean#L70-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleCohomology/SDecomposition.lean#L70-L72

import Mathlib
import Definitions.hex_cc.hex_8b.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Decomposition
import Definitions.hex_f4.hex_24.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_Infinite
import Definitions.hex_af.hex_40.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_Integral
import Definitions.hex_32.hex_f8.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_ExistsSIdelesCohomologyEqZero
import Definitions.hex_3d.hex_96.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_SDecomposition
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
open CategoryTheory Limits IsDedekindDomain NumberField GroundTheory.Global GroundTheory.Global.IdeleGroup
  GroundTheory.Global.SemiLocal GroundTheory.Global.AdeleBaseChange
universe u
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (S : Finset (HeightOneSpectrum (𝓞 K)))
omit [NumberField K]

theorem P2M_GroundTheory_ProfCoh_toSIdele___634f6332d7fc (σ : Gal(L/K)) (a : ↥(sIdelesSubmodule K L S)) :
    toSIdele S ((sIdeleRep K L S).ρ σ a) = σ • toSIdele S a := by sorry

alias «GroundTheory».«ProfCoh».«toSIdele_ρ» := P2M_GroundTheory_ProfCoh_toSIdele___634f6332d7fc
