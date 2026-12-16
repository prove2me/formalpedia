-- Prove2me | Theorems.hex_3a.hex_32.Thm_GlobalTheory_Mem_Col2_TC_TwModel_kerEquivC_of_isTw
-- name    : GlobalTheory.Mem.Col2.TC.TwModel.kerEquivC_of_isTw
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T09:36:07.459407+00:00
-- url     : https://prove2.me/theorems/3a32f0cd-a61f-58fd-aa4d-f9632c5b9fc7
-- title:
--   Tw Model: ker Equiv C of is Tw
-- statement:
--   The Tw Model construction uses the ker Equiv C of is Tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/TwistedLevelExtension.lean#L316-L329
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/TwistedLevelExtension.lean#L316-L329

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_e7.hex_93.Def_Formalism_LocalToGlobal_Columns_KOneCharacterTrivialNearOne
import Definitions.hex_16.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProdAbsNormDivsDvd
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_93.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsOkPins
import Definitions.hex_57.hex_01.Def_Formalism_LocalToGlobal_Columns_ChainTwKer
import Definitions.hex_d6.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertAtLeCongN
import Definitions.hex_26.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAfMemIntUIff
import Definitions.hex_d9.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TwistedLevelExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2
  GlobalTheory.Mem.Col2.TC Matrix
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.TwModel
attribute [local instance] GlobalTheory.Mem.Col2.starE

theorem GlobalTheory.Mem.Col2.TC.TwModel.kerEquivC_of_isTw {B : Base} {X : PreX B.toPre} {I : TC B X} (ht : I.IsTw) (h : I.Ok)
    (W : Wts B.fields (B.primes X).Word B.R) (a : I.ι) (u : B.Word)
    (hOk : ChTh.Ok (Ch := I.Ch) (I.cst a) (chTh W I.Ch I.sel (I.tup a) (I.cst a) I.A u (B.R.m - 2)))
    (b : (I.idx a).β (B.R.m - 2 + 1))
    (hY : YbHyp (R := B.R) I.sel (I.tup a) (I.cst a) (I.idx a) u (B.R.m - 2) b) :
    KerEquivC W I.Ch I.sel (I.tup a) (I.cst a) (I.idx a) I.A u (B.R.m - 2) b hY (rPsymF I.Ch) := by sorry
