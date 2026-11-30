-- Prove2me | Theorems.hex_41.hex_04.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_first_clause_cases
-- name    : Formalism.MainNotions.WeilJacquetShalikaLaw.Proof.first_clause_cases
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:56:38.392034+00:00
-- url     : https://prove2.me/theorems/4104c583-d203-5942-83a4-19ef150276ee
-- title:
--   Proof: first clause cases
-- statement:
--   The Proof construction uses the first clause cases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/AdmissibleIntegers/StatementsOfRemainingBound.lean#L25-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/AdmissibleIntegers/StatementsOfRemainingBound.lean#L25-L95

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_ba.hex_39.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_StatementsOfRemainingBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions Formalism.MainNotions.WeilJacquetShalikaLaw
open Formalism Formalism.MainNotions Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.MainNotions.WeilJacquetShalikaLaw.Proof
variable {D : D7} {L : SizeData₂ D} {X : Inst D L} {Y : LatInst D} {K : Consts} {c : LatCmp D} {Dx : DivX D} {T : TwForms D}
  {lev : LevelData D} {Xe : ErrX D} {ce : ErrC} {sp : ℝ}

theorem Formalism.MainNotions.WeilJacquetShalikaLaw.Proof.first_clause_cases
    (hNo : OrbitsWithoutOperator D L X K Dx T lev Xe ce sp) (hC : MediumInertPrimeLengthBound D L K Dx T lev Xe ce sp)
    (hD : LossAtDiscriminant D L K Dx T lev Xe ce sp)
    (hElse : DGamDef D → RestElse D Dx T sp) :
    ColumnValuationAwayFromTypePrimes D L K Dx T lev Xe ce sp := by sorry
