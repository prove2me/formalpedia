-- Prove2me | Theorems.hex_30.hex_e4.Thm_GlobalTheory_CompanionTheory_TwistZero_val_tw_zero
-- name    : GlobalTheory.CompanionTheory.TwistZero.val_tw_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T18:21:41.718301+00:00
-- url     : https://prove2.me/theorems/30e411cb-88a1-56eb-a09f-b83a72b74c0e
-- title:
--   Twist Zero: val tw zero
-- statement:
--   The Twist Zero construction uses the val tw zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedDatumValueAtZero.lean#L106-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedDatumValueAtZero.lean#L106-L113

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_38.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitInducedRepresentationHypothesis
import Definitions.hex_91.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedDatumValueAtZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2 lc)
open scoped NumberField.AdeleRing ValuativeRel
open Ad3.K.GL2LocalData
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwistZero

theorem GlobalTheory.CompanionTheory.TwistZero.val_tw_zero : ∀ (K : Type) [Field K] [NumberField K] (c : HeckeCharacter K) (v : Pl) (D : LM c v)
    (u : (Qv v)ˣ) (g : GL (Fin 2) (Qv v)), (D.tw u).val g 0 = D.val g 0 := by sorry
