-- Prove2me | Theorems.hex_3d.hex_3d.Thm_P2M_GlobalTheory_BotAlgI__twistedClassSums_isAlgebraic_cc7919d3ae9b
-- name    : P2M_GlobalTheory_BotAlgI__twistedClassSums_isAlgebraic_cc7919d3ae9b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T01:47:41.337597+00:00
-- url     : https://prove2.me/theorems/3d3db28b-d99c-5c87-a860-8b7cf94aaa28
-- title:
--   P2 M Global Theory Bot Alg I  twisted Class Sums is Algebraic cc7919d3ae9b: P2 M Global Theory Bot Alg I  twisted Class Sums is Algebraic cc7919d3ae9b
-- statement:
--   The P2 M Global Theory Bot Alg I  twisted Class Sums is Algebraic cc7919d3ae9b construction uses the P2 M Global Theory Bot Alg I  twisted Class Sums is Algebraic cc7919d3ae9b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/BottomTwistedClassSumsAlgebraic.lean#L16-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/BottomTwistedClassSumsAlgebraic.lean#L16-L30

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_4f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BottomTriangleDualPeriodAlgebraic
import Definitions.hex_cb.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducible
import Definitions.hex_5a.hex_49.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BottomClassSumEqFormula
import Definitions.hex_20.hex_71.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_NormSumCoefficientsIsAlgebraic
import Definitions.hex_d2.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BottomTriangleDualPeriodAlgebraicStatement
import Definitions.hex_fc.hex_50.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BottomTwistedClassSumsAlgebraic
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_c8.hex_a4.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_monomial
import Theorems.hex_ba.hex_47.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_monomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim
open Formalism.L2.Host (HChar)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RowEx MeasureTheory
open GlobalTheory GlobalTheory.BotAlgI'

theorem P2M_GlobalTheory_BotAlgI__twistedClassSums_isAlgebraic_cc7919d3ae9b : ∀ {D : D7} {T : Type} [Finite T] {L : LevCh D T} {μ₀ : T} {sc : Consts} {G : GridData L sc} {W : G.Weil}
    {i j : Fin D.R.m} {A A' WW : HSp D} {X : Tri T A A' WW}, _root_.GlobalTheory.FunPr.ThetaLocalInputs → (∀ D, GlobalTheory.NormSum.Inp D) → L.Is μ₀ →
    IsBottomTri W i j X →
    ∃ Ω : ℂ, Ω ≠ 0 ∧ ∀ t, ∀ h ∈ GfC WW, ∀ k, IsAlgebraic ℚ (X.I' W.ψ W.θ t (MvPolynomial.monomial k 1) h / Ω) := by sorry

alias «GlobalTheory».«BotAlgI'».«twistedClassSums_isAlgebraic» := P2M_GlobalTheory_BotAlgI__twistedClassSums_isAlgebraic_cc7919d3ae9b
