-- Prove2me | Theorems.hex_44.hex_78.Thm_Formalism_MainNotions_ColumnSystems_Pf_fact_multinomial_le
-- name    : Formalism.MainNotions.ColumnSystems.Pf.fact_multinomial_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:06:19.457216+00:00
-- url     : https://prove2.me/theorems/4478a904-b33e-52c4-8ebf-070ddae4cb2c
-- title:
--   Pf: fact multinomial le
-- statement:
--   The Pf construction uses the fact multinomial le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/FactorialExponentEqProd.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/FactorialExponentEqProd.lean#L11-L22

import Definitions.hex_33.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_FTDefs
import Definitions.hex_e0.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExponentFactorialAddSingleOne
import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
import Definitions.hex_b9.hex_b2.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_FactorialExponentEqProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial

theorem Formalism.MainNotions.ColumnSystems.Pf.fact_multinomial_le (p : ℕ) {α : Type} [DecidableEq α] (s : Finset α) (f : α → ℕ) :
    (Nat.multinomial s f).factorization p ≤ s.card * Nat.log p (∑ i ∈ s, f i) := by sorry
