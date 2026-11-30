-- Prove2me | Theorems.hex_0d.hex_19.Thm_GlobalTheory_T_exists_finset_valuation_div_le_one_of_isLocGen
-- name    : GlobalTheory.T.exists_finset_valuation_div_le_one_of_isLocGen
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:22:43.178806+00:00
-- url     : https://prove2.me/theorems/0d19a331-d347-4aa0-88b0-cc1dafbd0176
-- title:
--   T: exists finset valuation div le one of is Loc Gen
-- statement:
--   The T construction uses the exists finset valuation div le one of is Loc Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationDivLeOneCofiniteStatement.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationDivLeOneCofiniteStatement.lean#L8-L11

import Mathlib
import Definitions.hex_b5.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationDivLeOneCofinite
import Mathlib
import Definitions.hex_e8.hex_a5.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_DetIdeal
import Definitions.hex_e2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationDivLeOneCofiniteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped nonZeroDivisors
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_finset_valuation_div_le_one_of_isLocGen : ∀ (K : Type) [Field K] [NumberField K] (I : FractionalIdeal (𝓞 K)⁰ K) (u : K),
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), ∀ p ∉ S, ∀ a : K, Formalism.L2.LamCM.IsLocGen p a I → u ≠ 0 →
      p.valuation K (a / u) ≤ 1 := by sorry
