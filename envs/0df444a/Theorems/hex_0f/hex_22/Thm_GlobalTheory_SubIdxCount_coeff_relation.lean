-- Prove2me | Theorems.hex_0f.hex_22.Thm_GlobalTheory_SubIdxCount_coeff_relation
-- name    : GlobalTheory.SubIdxCount.coeff_relation
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:14:52.813165+00:00
-- url     : https://prove2.me/theorems/0f22513e-2fe9-57eb-a93f-0251f9b10aa9
-- title:
--   Sub Idx Count: coeff relation
-- statement:
--   The Sub Idx Count construction uses the coeff relation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NcardSublatticesOfIndexPrimePowerLe.lean#L88-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NcardSublatticesOfIndexPrimePowerLe.lean#L88-L94

import Mathlib
import Definitions.hex_b0.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FiniteResidueFieldPadicInt
import Definitions.hex_f8.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeOperatorAlternatingSeriesIdentityStatement
import Definitions.hex_d3.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ElementarySublatticesOfIndexDegreesQBinomialStatement
import Definitions.hex_f7.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NcardSublatticesOfIndexPrimePowerLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.LatHecke
open GlobalTheory GlobalTheory.SubIdxCount

theorem GlobalTheory.SubIdxCount.coeff_relation (q r n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (polP q r).coeff k * (hc q r (n - k) : ℂ) = 0 := by sorry
