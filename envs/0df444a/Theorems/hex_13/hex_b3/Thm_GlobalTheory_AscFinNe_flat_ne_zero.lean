-- Prove2me | Theorems.hex_13.hex_b3.Thm_GlobalTheory_AscFinNe_flat_ne_zero
-- name    : GlobalTheory.AscFinNe.flat_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-11T05:53:30.134063+00:00
-- url     : https://prove2.me/theorems/13b3d5c5-2695-50e1-a610-9a5b0645969a
-- title:
--   Asc Fin Ne: flat ne zero
-- statement:
--   The Asc Fin Ne construction uses the flat ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsUnfoldingFlatMapNeZeroFullRank.lean#L42-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsUnfoldingFlatMapNeZeroFullRank.lean#L42-L73

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_f9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousReprSymm
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_61.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergOperatorThetaFunctionalMixedSourceMode
import Definitions.hex_b8.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergThetaMixedModelTargetOfMixedModel
import Definitions.hex_29.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsThetaFunctionMixedCoordinateBumpMulCoreStatement
import Definitions.hex_ea.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelTargetBumpMulCoreThetaExistsStatement
import Definitions.hex_2a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaFunctionDeterminedByMixedCoordinatesStatement
import Definitions.hex_6c.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAdelicBumpPeriodicUnderAdjointLatticeStatement
import Definitions.hex_b9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GenericCharacterEqRealPartCharOnBumpSupportStatement
import Definitions.hex_d4.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PositiveRealPartTraceCharacterMemNhdsStatement
import Definitions.hex_c7.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactUnitriangularOfRationalMulMemCompactStatement
import Definitions.hex_4b.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlatMapProductDatumEqUnitriangularIntegralBumpStatement
import Definitions.hex_36.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ClassConditionsIsotropicHomFromFirstMixedCoordinStatement
import Definitions.hex_75.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ClassConditionsCoreFromMixedCoordinateFunctionStatement
import Definitions.hex_27.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnfoldingConditionsFromSecondMixedCoordinateStatement
import Definitions.hex_02.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnfoldingFlatMapNeZeroFullRank
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_49.hex_d1.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_transpose
import Theorems.hex_15.hex_41.Thm_GlobalTheory_Mem_Col2_IsSubLev_rat
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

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
open GlobalTheory GlobalTheory.AscFinNe
variable {D : D7}

theorem GlobalTheory.AscFinNe.flat_ne_zero : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∀ (V V₀ W W₀ : HSp D) (ρ σ : ℕ) (dV : HypDec V V₀ ρ) (dW : HypDec W W₀ σ) (s : Step ψ V V₀ W W₀ ρ σ) (x₀ : Matrix (Fin W.rank) (Fin ρ) D.host.E) (y : Mx D V₀.rank σ), LinearIndependent D.host.E x₀.transpose → ∀ p : Pieces V₀ W W₀ ρ σ, p.Is dV dW (rat x₀) ψ → ∃ Φ ∈ cls dV dW p (rat x₀) y ψ, flatS dV dW s (rat x₀) y Φ ≠ 0 := by sorry
