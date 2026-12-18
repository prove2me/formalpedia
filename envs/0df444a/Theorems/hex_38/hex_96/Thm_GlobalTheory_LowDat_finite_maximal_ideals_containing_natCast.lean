-- Prove2me | Theorems.hex_38.hex_96.Thm_GlobalTheory_LowDat_finite_maximal_ideals_containing_natCast
-- name    : GlobalTheory.LowDat.finite_maximal_ideals_containing_natCast
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T00:06:38.800755+00:00
-- url     : https://prove2.me/theorems/3896f5f4-5c97-5607-bb46-62245d43d64c
-- title:
--   Low Dat: finite maximal ideals containing nat Cast
-- statement:
--   The Low Dat construction uses the finite maximal ideals containing nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteMaximalIdealsContainingNatCast.lean#L10-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteMaximalIdealsContainingNatCast.lean#L10-L27

import Mathlib
import Definitions.hex_59.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHostUnitAddConjEqOne
import Definitions.hex_ff.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMaximalIdealsContainingNatCast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LowDat GlobalTheory.LowFilt
open GlobalTheory GlobalTheory.LowDat

theorem GlobalTheory.LowDat.finite_maximal_ideals_containing_natCast :
    ∀ {E : Type} [Field E] [NumberField E] (n : ℕ) (hn : 0 < n),
    {𝔮 : Ideal (𝓞 E) | 𝔮.IsMaximal ∧ (n : 𝓞 E) ∈ 𝔮}.Finite := by sorry
