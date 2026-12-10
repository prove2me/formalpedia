-- Prove2me | solution 1 for GlobalTheory.AscFinSupp.eq_zero_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T01:00:08.452688+00:00
-- url     : https://prove2.me/submissions/217d8eb6-21d4-4e71-861b-5f15065dccd1

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_f9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousReprSymm
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_61.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergOperatorThetaFunctionalMixedSourceMode
import Definitions.hex_b8.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergThetaMixedModelTargetOfMixedModel
import Definitions.hex_29.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsThetaFunctionMixedCoordinateBumpMulCoreStatement
import Definitions.hex_ea.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelTargetBumpMulCoreThetaExistsStatement
import Definitions.hex_2a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaFunctionDeterminedByMixedCoordinatesStatement
import Definitions.hex_6a.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GenericCharacterEqRealPartCharOnBumpSupport
import Theorems.hex_dc.hex_31.Thm_GlobalTheory_AscFinInhab_FCh_eq_zero_iff
import Theorems.hex_44.hex_00.Thm_GlobalTheory_AscFinInhab_RCh_eq_zero_iff
import Theorems.hex_32.hex_04.Thm_GlobalTheory_AscFinInhab_coordH_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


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
noncomputable section
open GlobalTheory GlobalTheory.AscFinSupp
namespace GlobalTheory.AscFinSupp
theorem _root_.solution {D : D7} {m n : ℕ} (z : Mx D m n) (h1 : z.map (infPart D) = 0) (h2 : z.map (finPart D) = 0) : z = 0 := by
  apply (GlobalTheory.AscFinInhab.coordH D m n).injective
  rw [GlobalTheory.AscFinInhab.coordH_apply, GlobalTheory.AscFinInhab.coordH_apply, (GlobalTheory.AscFinInhab.RCh_eq_zero_iff z).2 h1,
    (GlobalTheory.AscFinInhab.FCh_eq_zero_iff z).2 h2, map_zero, map_zero]
end GlobalTheory.AscFinSupp
