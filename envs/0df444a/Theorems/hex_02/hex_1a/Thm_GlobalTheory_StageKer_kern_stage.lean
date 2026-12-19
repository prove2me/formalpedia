-- Prove2me | Theorems.hex_02.hex_1a.Thm_GlobalTheory_StageKer_kern_stage
-- name    : GlobalTheory.StageKer.kern_stage
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T03:17:46.27284+00:00
-- url     : https://prove2.me/theorems/021a2425-e0ad-5aa0-aae1-e1e1b21093e8
-- title:
--   Stage Ker: kern stage
-- statement:
--   The Stage Ker construction uses the kern stage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StageTriangleIntegralVanishing.lean#L43-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StageTriangleIntegralVanishing.lean#L43-L76

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegIdxOfIsStd
import Definitions.hex_c8.hex_a1.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_AuxiliaryPrimeNeTypePrime
import Definitions.hex_77.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlkGLMem
import Definitions.hex_8c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStageTriangleTransferStatement
import Definitions.hex_ba.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStageTrianglePolynomialStatement
import Definitions.hex_d8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerStageThetaDictionaryExistsStatement
import Definitions.hex_e8.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSquareCommutativityProjection
import Definitions.hex_75.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StageTriangleIntegralVanishing
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset
open Formalism.DivisionValues (vw)
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.CMVal (IsHeckeL)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.SqTop
open GlobalTheory.ConstRatio (NegIdx Factor)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section

theorem GlobalTheory.StageKer.kern_stage : GlobalTheory.FunPr.Hypotheses₂ → GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.ThetaIntegralsAgree → GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.LocalMatching →
  GBig fun {D} T _ _ G μ₀ _ _ _ => ∀ (W : G.Weil) (S : GridChoice W Set.univ), IsStdChar D W.ψ (-1) →
    NumbersIn D.what₂.embLL S μ₀ → ∀ (i j : Fin D.R.m) (p q : ℕ) (A A' WW : HSp D) (X : Tri T A A' WW), GlobalTheory.SqTower.IsStageC W i j p q X →
      ∀ t t' P, X.I W.ψ W.θ t P = 0 → X.I W.ψ W.θ t' P = 0 := by sorry
