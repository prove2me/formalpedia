-- Prove2me | Theorems.hex_14.hex_50.Thm_GlobalTheory_JetsOne_col_chain
-- name    : GlobalTheory.JetsOne.col_chain
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:20:45.535524+00:00
-- url     : https://prove2.me/theorems/14501c61-6342-5b6b-83a1-a5176e44def0
-- title:
--   Jets One: col chain
-- statement:
--   The Jets One construction uses the col chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/JetsGrid.lean#L152-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/JetsGrid.lean#L152-L175

import Mathlib
import Definitions.hex_d3.hex_72.Def_Development_AutomorphicArithmetic_LocalEmbeddings_JetsGlue
import Definitions.hex_db.hex_79.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DenseOfPolynomialStdGaussianMemSchwartzStatement
import Definitions.hex_48.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LastColumnArrowRealAverageFunctionalStatement
import Definitions.hex_5f.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealActionOnVertexWeightContinuousStatement
import Definitions.hex_2c.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaFunOFockMovedVecTop
import Definitions.hex_50.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaKernelGridRationalLeftInvariant
import Definitions.hex_a2.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KerFockMovedReal
import Definitions.hex_29.hex_91.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMeasDefOfIsTermVol
import Definitions.hex_59.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacEqJets
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_8d.hex_97.Def_Development_AutomorphicArithmetic_LocalEmbeddings_JetsGrid
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_7f.hex_a4.Thm_GlobalTheory_HeckeParts_CentralRel_top
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.DefStep
open GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral (IsOpenCompactLevel IsDefiniteSpace)
open scoped ComplexOrder Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory GlobalTheory.JetsOne
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil} {U : Set T}

theorem GlobalTheory.JetsOne.col_chain (S : GridChoice W U) {μ0 : T} (hL : L.Is μ0) (P : PolCol G × PolRow G) (Λ0 : Module.Dual ℂ (VV ℂ (wt G (.top 0)))) :
    ∃ Λ : ∀ j, Module.Dual ℂ (VV ℂ (wt G (.top j))), Λ 0 = Λ0 ∧ ∀ t ∈ U, ∀ d : PureDat G t, (∀ j, S.Z.HasVec (d.1 j)) →
      ∀ n < D.R.m, ArrowOK (V := fun j => G.V (.top j)) (Mo := fun j => VV ℂ (wt G (.top j))) (colComp S d)
        (fun j => realAct W.θ S.N.fr (.top j)) (colKer S P d) Λ n := by sorry
