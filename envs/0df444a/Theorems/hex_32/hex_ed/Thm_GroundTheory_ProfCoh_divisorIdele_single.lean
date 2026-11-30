-- Prove2me | Theorems.hex_32.hex_ed.Thm_GroundTheory_ProfCoh_divisorIdele_single
-- name    : GroundTheory.ProfCoh.divisorIdele_single
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:01:16.383787+00:00
-- url     : https://prove2.me/theorems/32ed4b2b-0743-5b60-9031-2eb213a05627
-- title:
--   Prof Coh: divisor Idele single
-- statement:
--   The Prof Coh construction uses the divisor Idele single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/ClassFieldGSDefs.lean#L111-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/ClassFieldGSDefs.lean#L111-L114

import Mathlib
import Definitions.hex_d8.hex_d0.Def_GroundTheory_GlobalFields_ClassFieldConsequences_CongruenceSubgroupLeStandardOpenSubgroup
import Definitions.hex_04.hex_2c.Def_GroundTheory_GlobalFields_IdeleGroups_ClassGroup
import Definitions.hex_de.hex_c5.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SPicDefs
import Definitions.hex_9e.hex_c1.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGSDefs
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
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.Global.IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))

theorem GroundTheory.ProfCoh.divisorIdele_single (v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S}) (k : ℤ) :
    Additive.toMul (divisorIdele S (Finsupp.single v k)) =
      finiteEmbedding v.1 (localUniformizer v.1) ^ k := by sorry
