-- Prove2me | Theorems.hex_3c.hex_0f.Thm_GlobalTheory_CompanionTheory_RenumDS_mem_K
-- name    : GlobalTheory.CompanionTheory.RenumDS.mem_K
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:15:10.647391+00:00
-- url     : https://prove2.me/theorems/3c0f8680-2b93-5240-9d1b-4a6c983ee991
-- title:
--   Renum DS: mem K
-- statement:
--   The Renum DS construction uses the mem K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ContinuousUnitsRenSymm.lean#L37-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ContinuousUnitsRenSymm.lean#L37-L43

import Mathlib
import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_cd.hex_82.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_KTypesAbove
import Definitions.hex_8c.hex_26.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_GlobalTheory_ExistsExpUnitary
import Definitions.hex_95.hex_3e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ContinuousUnitsRenSymm
import Theorems.hex_f1.hex_7d.Thm_Formalism_L2_Host_Frame_mem_K
import Theorems.hex_f4.hex_0c.Thm_GlobalTheory_CoverModel_IsFormIso_mem_K

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset PI.UpqRep
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RenumDS
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RenumDS.mem_K {ε : Fin n → Bool} (r : Equiv.Perm (Fin n)) {g : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ Kset ε) :
    ren r g ∈ Kset (ε ∘ r) := by sorry
