-- Prove2me | Theorems.hex_3a.hex_c9.Thm_GlobalTheory_CompanionTheory_CtMeas_norm_ct
-- name    : GlobalTheory.CompanionTheory.CtMeas.norm_ct
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:30:29.893647+00:00
-- url     : https://prove2.me/theorems/3ac9049b-fae1-520f-98d3-d7b6fe0be73d
-- title:
--   Ct Meas: norm ct
-- statement:
--   The Ct Meas construction uses the norm ct property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedCoefficientMeasurableBounded.lean#L31-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedCoefficientMeasurableBounded.lean#L31-L40

import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_bc.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedCoefficientMeasurableBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CtMeas

theorem GlobalTheory.CompanionTheory.CtMeas.norm_ct {K : Type} [Field K] [NumberField K] {c : HeckeCharacter K} {v : Pl} (D : LM c v)
    (u : (Qv v)ˣ) : ‖D.ct u‖ = 1 := by sorry
