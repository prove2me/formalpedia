-- Prove2me | Theorems.hex_39.hex_7c.Thm_GroundTheory_ProfCoh_idelesCohomologyEquiv_apply
-- name    : GroundTheory.ProfCoh.idelesCohomologyEquiv_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T17:28:58.688314+00:00
-- url     : https://prove2.me/theorems/397cc546-890f-51cb-bdb7-ecef5cf816b3
-- title:
--   Prof Coh: ideles Cohomology Equiv apply
-- statement:
--   The Prof Coh construction uses the ideles Cohomology Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleCohomology.lean#L170-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleCohomology.lean#L170-L173

import Mathlib
import Definitions.hex_3d.hex_96.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_SDecomposition
import Definitions.hex_f8.hex_59.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_Decompose
import Definitions.hex_25.hex_8f.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_Ramified
import Definitions.hex_f0.hex_89.Def_GroundTheory_GlobalFields_KummerTheory_Splitting
import Definitions.hex_ad.hex_77.Def_GroundTheory_GlobalFields_KummerTheory_SplittingInfinite
import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_3e.hex_91.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology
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
  GroundTheory.Global.SemiLocal DirectSum
open scoped Pointwise
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable [IsGalois K L]

theorem GroundTheory.ProfCoh.idelesCohomologyEquiv_apply {n : ℕ} (hn : 1 ≤ n)
    (ξ : ⨁ v : Place K, cohomology (placeRep L v) n) :
    idelesCohomologyEquiv hn ξ = idelesCohomologySum L n ξ := by sorry

attribute [defeq] GroundTheory.ProfCoh.idelesCohomologyEquiv_apply
