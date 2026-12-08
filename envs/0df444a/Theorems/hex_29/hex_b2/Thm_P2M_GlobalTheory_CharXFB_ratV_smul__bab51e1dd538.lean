-- Prove2me | Theorems.hex_29.hex_b2.Thm_P2M_GlobalTheory_CharXFB_ratV_smul__bab51e1dd538
-- name    : P2M_GlobalTheory_CharXFB_ratV_smul__bab51e1dd538
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T22:31:52.123214+00:00
-- url     : https://prove2.me/theorems/29b2181b-8b24-5aa0-833c-5a00c9b89e9c
-- title:
--   P2 M Global Theory Char XFB rat V smul  bab51e1dd538: P2 M Global Theory Char XFB rat V smul  bab51e1dd538
-- statement:
--   The P2 M Global Theory Char XFB rat V smul  bab51e1dd538 construction uses the P2 M Global Theory Char XFB rat V smul  bab51e1dd538 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HermitianPairingFourierJacobiStepBasePointColumn.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HermitianPairingFourierJacobiStepBasePointColumn.lean#L27-L28

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_b0.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MxAtOfMemDepLat
import Definitions.hex_2b.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DepthLatticeGridRowStableWittTargetProjections
import Definitions.hex_75.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianPairingFourierJacobiStepBasePointColumn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory.CharXFB
noncomputable section
open GlobalTheory GlobalTheory.CharXFB
variable {D : D7}

theorem P2M_GlobalTheory_CharXFB_ratV_smul__bab51e1dd538 {n : ℕ} (c : D.host.E) (v : Fin n → D.host.E) : ratV (c • v) = incA D c • ratV v := by sorry

alias «GlobalTheory».«CharXFB».«ratV_smul'» := P2M_GlobalTheory_CharXFB_ratV_smul__bab51e1dd538
