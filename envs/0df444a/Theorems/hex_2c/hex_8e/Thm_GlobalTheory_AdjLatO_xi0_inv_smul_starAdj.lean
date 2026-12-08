-- Prove2me | Theorems.hex_2c.hex_8e.Thm_GlobalTheory_AdjLatO_xi0_inv_smul_starAdj
-- name    : GlobalTheory.AdjLatO.xi0_inv_smul_starAdj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T22:00:36.395281+00:00
-- url     : https://prove2.me/theorems/2c8e3554-a788-5b8d-b3c8-fc794233f2bf
-- title:
--   Adj Lat O: xi0 inv smul star Adj
-- statement:
--   The Adj Lat O construction uses the xi0 inv smul star Adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HermitianSkewAdjointMemAdjointHomLattice.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HermitianSkewAdjointMemAdjointHomLattice.lean#L45-L47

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

theorem GlobalTheory.AdjLatO.xi0_inv_smul_starAdj (S T : HSp D) (x : WO S T) :
    incA D D.host.xi0⁻¹ • GlobalTheory.IndefiniteRowSideFullHecke.SkewGramHalfModule.starAdj S T x = giA S ⬝ (adj x ⬝ gA T) := by sorry
