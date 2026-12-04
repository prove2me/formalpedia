-- Prove2me | Theorems.hex_2b.hex_f1.Thm_GlobalTheory_CompanionTheory_AdelEqProof_pFin_conjAd
-- name    : GlobalTheory.CompanionTheory.AdelEqProof.pFin_conjAd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T18:25:14.923336+00:00
-- url     : https://prove2.me/theorems/2bf17f64-6147-59d2-8ee4-2385926f0b53
-- title:
--   Adel Eq Proof: p Fin conj Ad
-- statement:
--   The Adel Eq Proof construction uses the p Fin conj Ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapPFinThetaGL.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapPFinThetaGL.lean#L39-L40

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_87.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapPFinThetaGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host
open GlobalTheory.BCT
open scoped Classical
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
open PositivityTheory.Rg.Tf.Loc (twConj)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdelEqProof
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n a b : ℕ}

theorem GlobalTheory.CompanionTheory.AdelEqProof.pFin_conjAd (x : Ad E) :
    pFin E (conjAd E x) = conjFin (IsCMField.complexConj E).toRingEquiv (pFin E x) := by sorry
