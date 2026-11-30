-- Prove2me | Theorems.hex_2c.hex_15.Thm_GlobalTheory_NB_LT_exists_algHom_X_add_C
-- name    : GlobalTheory.NB.LT.exists_algHom_X_add_C
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:23:24.96575+00:00
-- url     : https://prove2.me/theorems/2c155599-0f73-4138-8e94-edff279d66b9
-- title:
--   LT: exists alg Hom X add C
-- statement:
--   The LT construction uses the exists alg Hom X add C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAlgEquivXAddC.lean#L12-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAlgEquivXAddC.lean#L12-L29

import Mathlib
import Definitions.hex_4f.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdSubOfDvdSubX
import Definitions.hex_11.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAlgEquivXAddC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.NB.LT
open GlobalTheory GlobalTheory.NB GlobalTheory.NB.LT
open scoped PowerSeries.WithPiTopology

theorem GlobalTheory.NB.LT.exists_algHom_X_add_C {O : Type} [CommRing O] (I : Ideal O) [h : IsAdicComplete I O]
    (c : O) (hc : c ∈ I) : ∃ t : O⟦X⟧ →ₐ[O] O⟦X⟧, t X = X + C c := by sorry
