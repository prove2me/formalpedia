-- Prove2me | Theorems.hex_03.hex_22.Thm_GlobalTheory_Mem_Chr_TieModel_chiD_rat
-- name    : GlobalTheory.Mem.Chr.TieModel.chiD_rat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:50:34.638071+00:00
-- url     : https://prove2.me/theorems/03223e84-99d5-5f1c-a64d-f493f03ba27b
-- title:
--   Tie Model: chi D rat
-- statement:
--   The Tie Model construction uses the chi D rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ReferenceTupleNeBaseTuple.lean#L324-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ReferenceTupleNeBaseTuple.lean#L324-L328

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_36.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_8e.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ReferenceTupleNeBaseTuple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Chr.TieModel
open Formalism.BasicNotions Formalism.FrobeniusOrbits
variable {D : D7} {C : CharFrame D} {nch : NChoice D}

theorem GlobalTheory.Mem.Chr.TieModel.chiD_rat (T : DtTied D C) (k : D.host.Eˣ) :
    ((D.chiD (T.eDt (diagUnits D.host.E k)) : ℂˣ) : ℂ) =
      ∏ g : D.R.Psi, (embPsi D.host g k / starRingEnd ℂ (embPsi D.host g k))⁻¹ := by sorry
