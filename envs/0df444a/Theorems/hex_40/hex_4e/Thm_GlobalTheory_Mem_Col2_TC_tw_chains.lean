-- Prove2me | Theorems.hex_40.hex_4e.Thm_GlobalTheory_Mem_Col2_TC_tw_chains
-- name    : GlobalTheory.Mem.Col2.TC.tw_chains
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T08:12:02.45716+00:00
-- url     : https://prove2.me/theorems/404e9cec-691b-5a84-89f8-a08fe7b046d1
-- title:
--   TC: tw chains
-- statement:
--   The TC construction uses the tw chains property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TrueColumnChoiceTwistedChainsFormsClasses.lean#L464-L484
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TrueColumnChoiceTwistedChainsFormsClasses.lean#L464-L484

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
import Definitions.hex_75.hex_a0.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwSym
import Definitions.hex_b5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartsTupleTrivQ
import Definitions.hex_e1.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartLastStepTwistBasePointStatement
import Definitions.hex_ed.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianChartComplexRationalIntegralFormsStatement
import Definitions.hex_4d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondOperatorsOnChartsStatement
import Definitions.hex_fe.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryOfIsON
import Definitions.hex_a9.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartWiden
import Definitions.hex_8b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InclMulInvMul
import Definitions.hex_70.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyClassMapAboveLastStepStatement
import Definitions.hex_fb.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistPlacesPrimeToLevelAndTypePrimesStatement
import Definitions.hex_c1.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotTwistPlaceReferenceTupleStatement
import Definitions.hex_96.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassEquivReferenceTupleEqSelfStatement
import Definitions.hex_1e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroFormsIdentificationReferenceTupleEqSelfStatement
import Definitions.hex_86.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecoStabTrivial
import Definitions.hex_86.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepQOfReindex
import Definitions.hex_66.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPenultimateLevelCouplingCosetsStatement
import Definitions.hex_fd.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelJCharacterEqMemberOffPlacesStatement
import Definitions.hex_fb.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnChoiceTwistedChainsFormsClassesStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_f8.hex_7d.Thm_PI_QnHermHaar_starE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC
open scoped TensorProduct
set_option maxHeartbeats 8000000

theorem GlobalTheory.Mem.Col2.TC.tw_chains : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)), ∀ (l0 : I.Law0 l) (inQ : I.ι → HeightOneSpectrum (𝓞 (I.rec7 l Z).host.F) → Prop) (H : Formalism.L2.Herm.HermColsCh (I.rec7 l Z)) (F : ∀ u, FormsTiedSym (I.rec7 l Z) u (H.Ch u) (H.chOf u)), (∀ a v, inQ a v ↔ I.UnderQ a v) → (∀ u, I.StdF l Z u (F u) ∧ I.StdLvC l Z u (F u)) → CarH H F → (∀ u j v h, (F u).glevJ.fr j v h = 1) → ∃ (T : Formalism.L2.Herm.TwChTied (I.rec7 l Z) inQ) (J : Formalism.L2.Herm.TwChJointS T H) (W : TwFormsTiedS (I.rec7 l Z) (I.tw l l0 Z) T J F), Formalism.L2.Herm.TwChMu0 T ∧ I.StdW l Z l0 W ∧ Nonempty (SymmetricTwistedJointForms T F) := by sorry
