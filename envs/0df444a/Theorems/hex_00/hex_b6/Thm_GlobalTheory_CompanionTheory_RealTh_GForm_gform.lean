-- Prove2me | Theorems.hex_00.hex_b6.Thm_GlobalTheory_CompanionTheory_RealTh_GForm_gform
-- name    : GlobalTheory.CompanionTheory.RealTh.GForm.gform
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:55:24.97106+00:00
-- url     : https://prove2.me/theorems/00b6af4d-d295-5261-b54a-eb3f9f2fed59
-- title:
--   GForm: gform
-- statement:
--   The GForm construction uses the gform property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealThetaKernelFormula.lean#L206-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealThetaKernelFormula.lean#L206-L225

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

theorem GlobalTheory.CompanionTheory.RealTh.GForm.gform (n : ℤ) (a b c d r : ℝ) (hr : 0 < r) (hdet : a * d - b * c = 1) (z : ℂ) :
    rWR a b c d (fun y => PhiInf n (y * r)) z =
      (r : ℂ) ^ n.natAbs * ((d : ℂ) + Complex.I * ((c : ℂ) * (r : ℂ) ^ 2)) ^ (-((n.natAbs + 1 : ℕ) : ℤ)) *
        (if 0 ≤ n then (starRingEnd ℂ) z ^ n.natAbs else z ^ n.natAbs) *
        Complex.exp (2 * Real.pi * Complex.I * (((b : ℂ) + Complex.I * ((a : ℂ) * (r : ℂ) ^ 2)) /
          ((d : ℂ) + Complex.I * ((c : ℂ) * (r : ℂ) ^ 2))) * ((Complex.normSq z : ℝ) : ℂ)) := by sorry
