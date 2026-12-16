-- Prove2me | Theorems.hex_29.hex_b3.Thm_GlobalTheory_TopFlip_fourierSum_ind
-- name    : GlobalTheory.TopFlip.fourierSum_ind
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:53:43.695497+00:00
-- url     : https://prove2.me/theorems/29b34b54-394c-581d-8b7d-bd6edf4db084
-- title:
--   Top Flip: fourier Sum ind
-- statement:
--   The Top Flip construction uses the fourier Sum ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NotMemOfStanding.lean#L74-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NotMemOfStanding.lean#L74-L91

import Mathlib
import Definitions.hex_5c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMixModelB
import Definitions.hex_0e.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemSBOfIsNatDatum
import Definitions.hex_23.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMixedChartThroughWCoordinateStatement
import Definitions.hex_9a.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareStandingTripleThetaFirstStatement
import Definitions.hex_7d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceHalvesEqLinearModelLagrangiansStatement
import Definitions.hex_73.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedModelVacuumEqIntegralMatrixIndicatorStatement
import Definitions.hex_38.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedModelVacuumEqSmulIntegralMatrixIndicatorStatement
import Definitions.hex_2b.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridFrameLocalCompactMembershipStatement
import Definitions.hex_2d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigZetaIntegralEqSmulSmallZetaIntegralOfIntegralStatement
import Definitions.hex_0d.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaIntegralStandardPairFirstEqSecondStatement
import Definitions.hex_2c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardPairMemSchwartzBruhatOfConductorExponentStatement
import Definitions.hex_5d.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotMemOfStanding
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta Formalism.L2.DIV IsDedekindDomain NumberField MeasureTheory Matrix
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest GlobalTheory.SqTop GlobalTheory.SqTower GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.ChainFr GlobalTheory.SquareDict GlobalTheory.SquareComm GlobalTheory.BigNZ GlobalTheory.FlipMatch GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ Num IsTripleOf IsDatumA IsDatumB incM)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep Acts SInf At piW psiLoc chrW)
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory GlobalTheory.TopFlip
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {A A' C : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype C] [DecidableEq C]

theorem GlobalTheory.TopFlip.fourierSum_ind (ψ : AddChar k Circle) {ϖ : kˣ} (hϖ : IsUnif ϖ) (P : Finset C) (c : ℂ) :
    IsNatDatum ϖ 0 (c • Set.indicator {Z : Matrix A C k | ∀ r s, Z r s ∈ (ValuativeRel.valuation k).integer} (1 : Matrix A C k → ℂ)) ∧
    fourierSum ψ ϖ 0 P (c • Set.indicator {Z : Matrix A C k | ∀ r s, Z r s ∈ (ValuativeRel.valuation k).integer} 1) 0 = c := by sorry
