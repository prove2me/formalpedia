-- Prove2me | Theorems.hex_1a.hex_01.Thm_GlobalTheory_CompanionTheory_EulerThree_HalfWt_multipliable_sub
-- name    : GlobalTheory.CompanionTheory.EulerThree.HalfWt.multipliable_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:00:08.726349+00:00
-- url     : https://prove2.me/theorems/1a012275-96b5-56cd-b1ea-887f8975c166
-- title:
--   Half Wt: multipliable sub
-- statement:
--   The Half Wt construction uses the multipliable sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalLFactorRankThreeUnramified.lean#L71-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalLFactorRankThreeUnramified.lean#L71-L77

import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_1e.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnTprodCubicFactor
import Definitions.hex_97.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLFactorRankThreeUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
noncomputable section
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementSection (localChar)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EulerThree GlobalTheory.CompanionTheory.EulerThree.HalfWt
open GlobalTheory.CompanionTheory.EulerThree

theorem GlobalTheory.CompanionTheory.EulerThree.HalfWt.multipliable_sub (hE : faceMap_comp_succAbove_castSucc) (D : Dat) (c : HeckeCharacter ℚ) (A : Set Pl) {s : ℂ}
    (hs : 1 < s.re) :
    Multipliable fun v : A => cubicFactor (pOf v) (parA D c v) (parB c v) (parC D c v) s := by sorry
