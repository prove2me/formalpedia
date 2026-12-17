-- Prove2me | Theorems.hex_40.hex_1d.Thm_GlobalTheory_Mem_Col2_QChi_NearLev_exists_stepElt
-- name    : GlobalTheory.Mem.Col2.QChi.NearLev.exists_stepElt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:51:48.950078+00:00
-- url     : https://prove2.me/theorems/401d1454-b0c7-5f23-a241-debeed31aece
-- title:
--   Near Lev: exists step Elt
-- statement:
--   The Near Lev construction uses the exists step Elt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PenultimateChartLocalGroupMemNearLevelSet.lean#L110-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PenultimateChartLocalGroupMemNearLevelSet.lean#L110-L120

import Mathlib
import Definitions.hex_a9.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartWiden
import Definitions.hex_d6.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValLtOfRedM
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_c6.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NearPair
import Definitions.hex_89.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelElementSameCharacterNearBad
import Definitions.hex_04.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelElementAtBadPrimesIntegralAndNearStatement
import Definitions.hex_57.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicMatrixCongruenceMoveRationalFrameStatement
import Definitions.hex_cb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdPointMatrixAndInverseIntegralAtEveryPrimeStatement
import Definitions.hex_84.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMiddleStepLevelInverseLiftsStatement
import Definitions.hex_7f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicMatrixCongruenceBadPrimeIffCompletionStatement
import Definitions.hex_22.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartPointsFramesCongrAwayFromBadPrimes
import Definitions.hex_e6.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PenultimateChartLocalGroupMemNearLevelSet
import Theorems.hex_e3.hex_d4.Thm_Formalism_ELL_FormalGroupPointsParam_sm
import Theorems.hex_5c.hex_4f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_rep
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.QChi GlobalTheory.Mem.Col2.QChi.NearLev
set_option maxHeartbeats 4000000

theorem GlobalTheory.Mem.Col2.QChi.NearLev.exists_stepElt : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)) (u : B.Word) (a : I.ι) (i : ℕ) (hi : i ≤ B.R.m) (bad : Set (HeightOneSpectrum (𝓞 (I.rec7 l Z).host.F))) (Ch : Type) (chOf : (I.stp u a i).Cl → Ch) (K : Charts I l Z u a i hi bad chOf) (k : Ch → GA B (B.R.N i)), ReadsAt I l Z K k → ∀ (c : (I.stp u a i).Cl) (κ : (K (chOf c)).lev.U), ∃ κ' : (I.stp u a i).G c.1, Keeps I κ' ((I.stp u a i).rep c) ∧ ∀ (P : SBof I a) (f : GL (Fin ((I.rec7 l Z).R.N i)) (I.rec7 l Z).host.E), GlobalTheory.TwU.CongAt (GlobalTheory.TwU.seamP (sm I l Z) P.1) ((I.cst a).D P) ((show GL (Fin ((I.rec7 l Z).R.N i)) (AfE (I.rec7 l Z).host.F (I.rec7 l Z).host.E) from k (chOf c))⁻¹ * GlobalTheory.TwU.ratA (I.rec7 l Z).host.F f) → GlobalTheory.TwU.CongAt (GlobalTheory.TwU.seamP (sm I l Z) P.1) ((I.cst a).D P) ((GlobalTheory.TwU.ratA (I.rec7 l Z).host.F f)⁻¹ * (show GL (Fin ((I.rec7 l Z).R.N i)) (AfE (I.rec7 l Z).host.F (I.rec7 l Z).host.E) from k (chOf c))) → ∀ (g : Sp B.fields.E (B.R.N i) ≃ₗ[B.fields.E] Sp B.fields.E (B.R.N i)), LiftsInv I κ' P g → GlobalTheory.TwU.InFrame (i := i) (sm I l Z) (fun _ : SBof I a => f) (I.cst a).D P κ.1 g := by sorry
