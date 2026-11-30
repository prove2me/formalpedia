-- Prove2me | Theorems.hex_21.hex_c9.Thm_GlobalTheory_SubIdxCount_elem_coeff
-- name    : GlobalTheory.SubIdxCount.elem_coeff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:14:53.693596+00:00
-- url     : https://prove2.me/theorems/21c9b6e2-1d0f-5f16-870b-0f17c7ea8b8b
-- title:
--   Sub Idx Count: elem coeff
-- statement:
--   The Sub Idx Count construction uses the elem coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NcardSublatticesOfIndexPrimePowerLe.lean#L103-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NcardSublatticesOfIndexPrimePowerLe.lean#L103-L120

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
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Finite (IsLocalRing.ResidueField O)] [Field K] [Algebra O K] [IsFractionRing O K]

theorem GlobalTheory.SubIdxCount.elem_coeff (r : ℕ) (L : Lat O K r) (k : ℕ) :
    (-1 : ℂ) ^ k * (qRes O : ℂ) ^ (k * (k - 1) / 2) * ((subElem k L).ncard : ℂ) =
      (polP (qRes O) r).coeff k := by sorry
