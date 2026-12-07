-- Prove2me | Theorems.hex_29.hex_d7.Thm_GroundTheory_ProfCoh_mem_unitsLevel_zero_iff
-- name    : GroundTheory.ProfCoh.mem_unitsLevel_zero_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:52:50.617064+00:00
-- url     : https://prove2.me/theorems/29d7e126-ec50-538e-90e6-f108b32afde6
-- title:
--   Prof Coh: mem units Level zero iff
-- statement:
--   The Prof Coh construction uses the mem units Level zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/ClassFieldGSPresentation.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/ClassFieldGSPresentation.lean#L17-L22

import Mathlib
import Definitions.hex_19.hex_c7.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGSUnram
import Definitions.hex_29.hex_cc.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGSPresentation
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
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.Global.IdeleGroup Function
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}

theorem GroundTheory.ProfCoh.mem_unitsLevel_zero_iff {v : HeightOneSpectrum (𝓞 K)} {x : (v.adicCompletion K)ˣ} :
    x ∈ unitsLevel v 0 ↔ Valued.v (x : v.adicCompletion K) = 1 := by sorry
