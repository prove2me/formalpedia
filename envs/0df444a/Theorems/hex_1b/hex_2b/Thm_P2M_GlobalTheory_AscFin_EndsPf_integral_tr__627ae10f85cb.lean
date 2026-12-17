-- Prove2me | Theorems.hex_1b.hex_2b.Thm_P2M_GlobalTheory_AscFin_EndsPf_integral_tr__627ae10f85cb
-- name    : P2M_GlobalTheory_AscFin_EndsPf_integral_tr__627ae10f85cb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:00:53.55943+00:00
-- url     : https://prove2.me/theorems/1b2bd6b7-6482-5e28-b212-529b38864866
-- title:
--   P2 M Global Theory Asc Fin Ends Pf integral tr  627ae10f85cb: P2 M Global Theory Asc Fin Ends Pf integral tr  627ae10f85cb
-- statement:
--   The P2 M Global Theory Asc Fin Ends Pf integral tr  627ae10f85cb construction uses the P2 M Global Theory Asc Fin Ends Pf integral tr  627ae10f85cb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/StandardAuxiliaryFramesFitGridEnds.lean#L162-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/StandardAuxiliaryFramesFitGridEnds.lean#L162-L165

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_ce.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentBesselCharacterLaws
import Definitions.hex_bd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsWeilDatumAnisotropicKernelPair
import Definitions.hex_a9.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesPerHaarScale
import Definitions.hex_ce.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StandardAuxiliaryFramesFitGridEnds
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory GlobalTheory.AscFin GlobalTheory.AscFin.EndsPf

theorem P2M_GlobalTheory_AscFin_EndsPf_integral_tr__627ae10f85cb {D : D7} {S : HSp D} {N N' : Subgroup (GA D S)} (hN : N = N') (ν : Measure N) (𝓝 : Set N)
    (f : GA D S → ℂ) : ∫ n in GlobalTheory.RowChain.trSet hN 𝓝, f n.1 ∂(GlobalTheory.RowChain.trMeas hN ν) = ∫ n in 𝓝, f n.1 ∂ν := by sorry

alias «GlobalTheory».«AscFin».«EndsPf».«integral_tr'» := P2M_GlobalTheory_AscFin_EndsPf_integral_tr__627ae10f85cb
