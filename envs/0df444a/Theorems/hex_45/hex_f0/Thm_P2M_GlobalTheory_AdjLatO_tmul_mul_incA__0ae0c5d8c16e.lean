-- Prove2me | Theorems.hex_45.hex_f0.Thm_P2M_GlobalTheory_AdjLatO_tmul_mul_incA__0ae0c5d8c16e
-- name    : P2M_GlobalTheory_AdjLatO_tmul_mul_incA__0ae0c5d8c16e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T22:05:14.381051+00:00
-- url     : https://prove2.me/theorems/45f069ff-7091-52cd-b75f-5bea05072f39
-- title:
--   P2 M Global Theory Adj Lat O tmul mul inc A  0ae0c5d8c16e: P2 M Global Theory Adj Lat O tmul mul inc A  0ae0c5d8c16e
-- statement:
--   The P2 M Global Theory Adj Lat O tmul mul inc A  0ae0c5d8c16e construction uses the P2 M Global Theory Adj Lat O tmul mul inc A  0ae0c5d8c16e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HermitianSkewAdjointMemAdjointHomLattice.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HermitianSkewAdjointMemAdjointHomLattice.lean#L23-L26

import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_6c.hex_62.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianSkewAdjointMemAdjointHomLattice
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
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.AdjLatO
variable {D : D7}

theorem P2M_GlobalTheory_AdjLatO_tmul_mul_incA__0ae0c5d8c16e (g e : D.host.E) (x : AF D.host.F) :
    (x ⊗ₜ[D.host.F] e) * incA D g = x ⊗ₜ[D.host.F] (e * g) := by sorry

alias «GlobalTheory».«AdjLatO».«tmul_mul_incA'» := P2M_GlobalTheory_AdjLatO_tmul_mul_incA__0ae0c5d8c16e
