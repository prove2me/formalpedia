-- Prove2me | Theorems.hex_3f.hex_83.Thm_GlobalTheory_ParamLabel_isCuspOf_cuspOn
-- name    : GlobalTheory.ParamLabel.isCuspOf_cuspOn
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:18:13.262596+00:00
-- url     : https://prove2.me/theorems/3f838099-389e-5c99-9208-f87f17d988a4
-- title:
--   Param Label: is Cusp Of cusp On
-- statement:
--   The Param Label construction uses the is Cusp Of cusp On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GreenCuspidalCharIsCuspidalOfMinpolyOfParam.lean#L102-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GreenCuspidalCharIsCuspidalOfMinpolyOfParam.lean#L102-L152

import Mathlib
import Definitions.hex_6a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelsCharOne
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
import Definitions.hex_c7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLabel
import Definitions.hex_58.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalCharExistsOfGreen
import Definitions.hex_4e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_FinsumUnipotentRadicalEqZeroStatement
import Definitions.hex_0a.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_ExponentRegularOfNatDegreeMinpolyGeneratorPowStatement
import Definitions.hex_74.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_InvariantSubspaceMobiusInverseCharpolyOfIrreduciStatement
import Definitions.hex_64.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GreenCuspidalCharIsCuspidalOfMinpolyOfParam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ParamLabel
open Polynomial GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.GLq GlobalTheory.GoodCharsCompare GlobalTheory.IndefiniteRowSideFullHecke.CuspValueComparison
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.ParamLabel.isCuspOf_cuspOn (L : LabelDatum p) {ι : Type} [Fintype ι] [DecidableEq ι]
    (θ : Tor p (Fintype.card ι) →* ℂˣ) (x : Fbar p) (hd : 0 < Fintype.card ι) (hL : LabelsChar L θ x)
    (hx : (minpoly (ZMod p) x).natDegree = Fintype.card ι) : IsCuspOf L (minpoly (ZMod p) x) (cuspOn θ) := by sorry
