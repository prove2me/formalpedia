-- Prove2me | Theorems.hex_16.hex_84.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_commute_aeval_of_commute_alt
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.commute_aeval_of_commute_alt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:40:31.270178+00:00
-- url     : https://prove2.me/theorems/16846e6f-1121-553f-a4fd-c51d6d50fe89
-- title:
--   Lem K: commute aeval of commute alt
-- statement:
--   The Lem K construction uses the commute aeval of commute alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/PartialSumRootEq.lean#L87-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/PartialSumRootEq.lean#L87-L94

import Definitions.hex_db.hex_18.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_VermaCone
import Definitions.hex_16.hex_61.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_VermaProductIdentity
import Definitions.hex_a2.hex_e1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_KhwWeightEqOfIrr
import Definitions.hex_7b.hex_4d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_PartialSumRootEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {X : Type*} [AddCommGroup X] [Module ℂ X] {ε : Fin n → Bool} {A : Fin n → Fin n → Module.End ℂ X}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.commute_aeval_of_commute_alt {B : Module.End ℂ X} (hB : ∀ a b, ε a = ε b → Commute (A a b) B) (u : X) :
    ∀ l, KirrLow ε l → kirrWord A (B u) l = B (kirrWord A u l)
  := by sorry
