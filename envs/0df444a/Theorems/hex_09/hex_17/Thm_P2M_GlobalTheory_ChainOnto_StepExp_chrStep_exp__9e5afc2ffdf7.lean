-- Prove2me | Theorems.hex_09.hex_17.Thm_P2M_GlobalTheory_ChainOnto_StepExp_chrStep_exp__9e5afc2ffdf7
-- name    : P2M_GlobalTheory_ChainOnto_StepExp_chrStep_exp__9e5afc2ffdf7
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:39:29.316917+00:00
-- url     : https://prove2.me/theorems/09170e7f-f951-5d46-a1fa-a9a6cb3ddb0d
-- title:
--   P2 M Global Theory Chain Onto Step Exp chr Step exp  9e5afc2ffdf7: P2 M Global Theory Chain Onto Step Exp chr Step exp  9e5afc2ffdf7
-- statement:
--   The P2 M Global Theory Chain Onto Step Exp chr Step exp  9e5afc2ffdf7 construction uses the P2 M Global Theory Chain Onto Step Exp chr Step exp  9e5afc2ffdf7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaChainStepWeilDatumNonzeroFockVacuum.lean#L19-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaChainStepWeilDatumNonzeroFockVacuum.lean#L19-L29

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_0e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasInfExpOfOrder
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_12.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainStepWeilDatumNonzeroFockVacuum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.PairLift GlobalTheory.Chain.RealIt
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ChainOnto GlobalTheory.ChainOnto.StepExp
variable {D : D7}

theorem P2M_GlobalTheory_ChainOnto_StepExp_chrStep_exp__9e5afc2ffdf7 {c : Com D} (hc : c.Is) (k : Fin D.R.m) (τ : D.what₂.Tau) :
    HasInfExp D (c.chS ((k : ℕ) + 1)) τ (expS D k τ) ∧ HasInfExp D (c.chT ((k : ℕ) + 1)) τ (expT D k τ) := by sorry

alias «GlobalTheory».«ChainOnto».«StepExp».«chrStep_exp'» := P2M_GlobalTheory_ChainOnto_StepExp_chrStep_exp__9e5afc2ffdf7
