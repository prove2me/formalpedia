-- Prove2me | Theorems.hex_06.hex_54.Thm_GlobalTheory_Mem_R3_Dat_exAt_transfer
-- name    : GlobalTheory.Mem.R3.Dat.exAt_transfer
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T01:15:08.008855+00:00
-- url     : https://prove2.me/theorems/0654b0f1-ccdf-57ee-a270-0f2a343011c3
-- title:
--   Dat: ex At transfer
-- statement:
--   The Dat construction uses the ex At transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NonzeroIndexPlacesTransferAlongSameFiniteGroup.lean#L142-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NonzeroIndexPlacesTransferAlongSameFiniteGroup.lean#L142-L142

import Mathlib
import Definitions.hex_39.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReplacementValuesBaseLevelTypePartsEq
import Definitions.hex_a9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeIdempotentCoeffAcrossLayers
import Definitions.hex_d4.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SetUnipotentTranslate
import Definitions.hex_d9.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonzeroIndexPlacesTransferAlongSameFiniteGroup
import Theorems.hex_ff.hex_dc.Thm_Formalism_HN_Rerealization_transfer
import Theorems.hex_87.hex_2d.Thm_Formalism_SLP_P_transfer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links
open Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Lev Formalism.L2.Pj Formalism.L2.Host
open GlobalTheory.RealGeo GlobalTheory.Mem.Col2
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Tr
variable {B : Base} {C : Cols B} {a b : Late B C} {px : PreX B.toPre} {I : ColIn B px} {hX : B.fields.Ok} {T : Top.TwDat B}
  {Wt : Set B.places.Pl}
open GlobalTheory.Mem.R3.Dat
variable (s : SameGrp a b) (z : Dat a.st I hX T Wt)
variable {z}

theorem GlobalTheory.Mem.R3.Dat.exAt_transfer (h : z.R.toRealDat.ExAt) : (z.transfer s).R.toRealDat.ExAt := by sorry
