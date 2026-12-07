-- Prove2me | Theorems.hex_3c.hex_ed.Thm_GlobalTheory_CompanionTheory_RealTh_GForm_pol_ofReal
-- name    : GlobalTheory.CompanionTheory.RealTh.GForm.pol_ofReal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:32:30.433039+00:00
-- url     : https://prove2.me/theorems/3cedf981-1603-5761-a707-179238900ab8
-- title:
--   GForm: pol of Real
-- statement:
--   The GForm construction uses the pol of Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealThetaKernelFormula.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealThetaKernelFormula.lean#L23-L25

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_89.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilThetaRealization
import Definitions.hex_38.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealThetaKernelFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th ComplexConjugate
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealTh GlobalTheory.CompanionTheory.RealTh.GForm

theorem GlobalTheory.CompanionTheory.RealTh.GForm.pol_ofReal (n : ℤ) (r : ℝ) : pol n (r : ℂ) = (r : ℂ) ^ n.natAbs := by sorry
