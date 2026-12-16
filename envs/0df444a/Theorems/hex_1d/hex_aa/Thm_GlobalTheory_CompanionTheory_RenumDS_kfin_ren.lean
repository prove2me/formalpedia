-- Prove2me | Theorems.hex_1d.hex_aa.Thm_GlobalTheory_CompanionTheory_RenumDS_kfin_ren
-- name    : GlobalTheory.CompanionTheory.RenumDS.kfin_ren
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:08:05.549713+00:00
-- url     : https://prove2.me/theorems/1daa3708-3c60-547b-ac1f-2f1e01dedbe2
-- title:
--   Renum DS: kfin ren
-- statement:
--   The Renum DS construction uses the kfin ren property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ContinuousUnitsRenSymm.lean#L100-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ContinuousUnitsRenSymm.lean#L100-L103

import Mathlib
import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_cd.hex_82.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_KTypesAbove
import Definitions.hex_8c.hex_26.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_GlobalTheory_ExistsExpUnitary
import Definitions.hex_95.hex_3e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ContinuousUnitsRenSymm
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
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ε ε₁ : Fin n → Bool} {r : Equiv.Perm (Fin n)} {τ τ' : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem GlobalTheory.CompanionTheory.RenumDS.kfin_ren (hε : ε₁ = ε ∘ r) (hτ : ∀ g, τ' g = τ (ren r g)) {v : H}
    (h : IsKFin ε₁ τ v) : IsKFin ε τ' v := by sorry
