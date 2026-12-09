-- Prove2me | Theorems.hex_37.hex_3e.Thm_P2M_GlobalTheory_AscFinStab_heisO_smul___e5721281a1ea
-- name    : P2M_GlobalTheory_AscFinStab_heisO_smul___e5721281a1ea
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T18:20:43.63031+00:00
-- url     : https://prove2.me/theorems/373eda95-0a29-5d03-b64a-088b4e500b7f
-- title:
--   P2 M Global Theory Asc Fin Stab heis O smul   e5721281a1ea: P2 M Global Theory Asc Fin Stab heis O smul   e5721281a1ea
-- statement:
--   The P2 M Global Theory Asc Fin Stab heis O smul   e5721281a1ea construction uses the P2 M Global Theory Asc Fin Stab heis O smul   e5721281a1ea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DoubleMixedModelClassStableFlatVacua.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DoubleMixedModelClassStableFlatVacua.lean#L35-L39

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_28.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatThetaMapsConvergeThetaFunctions
import Definitions.hex_75.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapIntertwinesCoreHeisenbergOperators
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_f9.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DoubleMixedModelClassStableFlatVacua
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
open GlobalTheory GlobalTheory.AscFinStab
variable {D : D7}

theorem P2M_GlobalTheory_AscFinStab_heisO_smul___e5721281a1ea (ψ : AddChar (AF D.host.F) ℂ) {S T : HSp D} (w : WO S T) (c : ℂ) (g : WO S T → ℂ) :
    heisO ψ S T w (c • g) = c • heisO ψ S T w g := by sorry

alias «GlobalTheory».«AscFinStab».«heisO_smul''» := P2M_GlobalTheory_AscFinStab_heisO_smul___e5721281a1ea
