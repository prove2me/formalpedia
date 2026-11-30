-- Prove2me | Theorems.hex_33.hex_a4.Thm_Formalism_MainNotions_flipOneThree_Pf_sum_pi_marginal_injective
-- name    : Formalism.MainNotions.flipOneThree.Pf.sum_pi_marginal_injective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:03:20.121789+00:00
-- url     : https://prove2.me/theorems/33a425af-9961-5f02-a466-3377f8636efa
-- title:
--   Pf: sum pi marginal injective
-- statement:
--   The Pf construction uses the sum pi marginal injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/LocalHypothesisOfGlobal.lean#L58-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/LocalHypothesisOfGlobal.lean#L58-L72

import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_03.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SgSegUnique
import Definitions.hex_a9.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LocalHypothesisOfGlobal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree

theorem Formalism.MainNotions.flipOneThree.Pf.sum_pi_marginal_injective {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (φ : ι' → ι)
    (hφ : Function.Injective φ) (S : Finset ℕ) (g : (ι' → ℕ) → ℝ) :
    ∑ A ∈ Fintype.piFinset (fun _ : ι => S), g (A ∘ φ) =
      (S.card : ℝ) ^ (Fintype.card ι - Fintype.card ι') * ∑ A' ∈ Fintype.piFinset (fun _ : ι' => S), g A' := by sorry
