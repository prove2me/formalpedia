-- Prove2me | Theorems.hex_3f.hex_bc.Thm_GlobalTheory_T_twistedPointRow_admissible_trueColumns
-- name    : GlobalTheory.T.twistedPointRow_admissible_trueColumns
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:28:05.859508+00:00
-- url     : https://prove2.me/theorems/3fbcedef-bbfe-5908-84d0-bd7aed37471e
-- title:
--   T: twisted Point Row admissible true Columns
-- statement:
--   The T construction uses the twisted Point Row admissible true Columns property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TwistedPointRowAdmissibleTrueColumnsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TwistedPointRowAdmissibleTrueColumnsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_90.hex_06.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistedPointRowAdmissibleTrueColumns
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_60.hex_35.Def_Formalism_LocalToGlobal_GroupLattices_AdmissibleAtGeneratorPlaces
import Definitions.hex_01.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistedPointRowAdmissibleTrueColumnsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.twistedPointRow_admissible_trueColumns : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)) (l0 : I.Law0 l), Formalism.L2.G.Adm2InU.TwistedPointIntegral (I.rec7 l Z) (I.tw l l0 Z) := by sorry
