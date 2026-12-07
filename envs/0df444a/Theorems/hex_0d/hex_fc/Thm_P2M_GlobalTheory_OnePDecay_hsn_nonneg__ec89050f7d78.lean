-- Prove2me | Theorems.hex_0d.hex_fc.Thm_P2M_GlobalTheory_OnePDecay_hsn_nonneg__ec89050f7d78
-- name    : P2M_GlobalTheory_OnePDecay_hsn_nonneg__ec89050f7d78
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T21:10:08.256788+00:00
-- url     : https://prove2.me/theorems/0dfc40c6-c256-5ef7-aac2-874288e25525
-- title:
--   P2 M Global Theory One PDecay hsn nonneg  ec89050f7d78: P2 M Global Theory One PDecay hsn nonneg  ec89050f7d78
-- statement:
--   The P2 M Global Theory One PDecay hsn nonneg  ec89050f7d78 construction uses the P2 M Global Theory One PDecay hsn nonneg  ec89050f7d78 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DecayWeightOneParamTranslateLeConstMul.lean#L33-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DecayWeightOneParamTranslateLeConstMul.lean#L33-L33

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_66.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DecayWeightOneParamTranslateLeConstMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
noncomputable section
open GlobalTheory GlobalTheory.OnePDecay

theorem P2M_GlobalTheory_OnePDecay_hsn_nonneg__ec89050f7d78 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ hsn A := by sorry

alias «GlobalTheory».«OnePDecay».«hsn_nonneg'» := P2M_GlobalTheory_OnePDecay_hsn_nonneg__ec89050f7d78
