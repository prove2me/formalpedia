-- Prove2me | Theorems.hex_1d.hex_af.Thm_GlobalTheory_LatHecke_sum_alt_card_subElem_ge
-- name    : GlobalTheory.LatHecke.sum_alt_card_subElem_ge
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:26:29.953881+00:00
-- url     : https://prove2.me/theorems/1daf6f92-09d0-557b-b7aa-2ded20b2a36d
-- title:
--   Lat Hecke: sum alt card sub Elem ge
-- statement:
--   The Lat Hecke construction uses the sum alt card sub Elem ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SumAlternatingCardElementarySublatticesAbove.lean#L8-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SumAlternatingCardElementarySublatticesAbove.lean#L8-L134

import Mathlib
import Definitions.hex_b0.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FiniteResidueFieldPadicInt
import Definitions.hex_15.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_QBinomialSumCardQuotientSubspacesStatement
import Definitions.hex_2a.hex_40.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumAlternatingCardElementarySublatticesAbove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LatHecke
open GlobalTheory GlobalTheory.LatHecke

theorem GlobalTheory.LatHecke.sum_alt_card_subElem_ge : ∀ (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Finite (IsLocalRing.ResidueField O)] [Field K] [Algebra O K] [IsFractionRing O K] (r : ℕ) (n : ℕ)
    (L M : Lat O K r), 1 ≤ n → M ∈ subIdx n L →
    ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * (qRes O : ℂ) ^ (k * (k - 1) / 2) *
      (({M' | M' ∈ subElem k L ∧ M.1 ≤ M'.1} : Set (Lat O K r)).ncard : ℂ) = 0 := by sorry
