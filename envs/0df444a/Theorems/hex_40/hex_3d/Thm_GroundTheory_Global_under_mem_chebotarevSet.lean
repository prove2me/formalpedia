-- Prove2me | Theorems.hex_40.hex_3d.Thm_GroundTheory_Global_under_mem_chebotarevSet
-- name    : GroundTheory.Global.under_mem_chebotarevSet
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:17:15.83702+00:00
-- url     : https://prove2.me/theorems/403de9a7-7931-5fe2-9c06-90dc67aad769
-- title:
--   Global: under mem chebotarev Set
-- statement:
--   The Global construction uses the under mem chebotarev Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/ChebotarevCount.lean#L119-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/ChebotarevCount.lean#L119-L133

import Mathlib
import Definitions.hex_9a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevFrobenius
import Definitions.hex_f0.hex_89.Def_GroundTheory_GlobalFields_KummerTheory_Splitting
import Definitions.hex_2d.hex_ed.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IntermediateField AdeleBaseChange
open scoped Pointwise
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem GroundTheory.Global.under_mem_chebotarevSet (σ : Gal(L/K))
    {u : HeightOneSpectrum (𝓞 (fixedField (Subgroup.zpowers σ)))} (hu : u ∈ deuringSet σ) :
    HeightOneSpectrum.under (𝓞 K) u ∈ chebotarevSet {τ : Gal(L/K) | IsConj σ τ} := by sorry
