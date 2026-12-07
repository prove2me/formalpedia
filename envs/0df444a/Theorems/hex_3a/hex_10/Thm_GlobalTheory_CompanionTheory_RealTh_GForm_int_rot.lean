-- Prove2me | Theorems.hex_3a.hex_10.Thm_GlobalTheory_CompanionTheory_RealTh_GForm_int_rot
-- name    : GlobalTheory.CompanionTheory.RealTh.GForm.int_rot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:54:07.051652+00:00
-- url     : https://prove2.me/theorems/3a10a212-ab56-5f09-96cf-09bb6b680d9e
-- title:
--   GForm: int rot
-- statement:
--   The GForm construction uses the int rot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealThetaKernelFormula.lean#L49-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealThetaKernelFormula.lean#L49-L94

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

theorem GlobalTheory.CompanionTheory.RealTh.GForm.int_rot (n : ℤ) (a d c r ρ : ℝ) (hc : c ≠ 0) (ω : Circle) :
    ∫ u, Complex.exp (2 * Real.pi * Complex.I *
        (((a * Complex.normSq ((ρ : ℂ) * ω) + d * Complex.normSq u -
          2 * (conj ((ρ : ℂ) * ω) * u).re) / c : ℝ) : ℂ)) * PhiInf n (u * r) ∂volC =
    2 * (Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (ρ : ℂ) ^ 2 / c)) *
      (r : ℂ) ^ n.natAbs * pol n ω * gJ (gA c d r) (-(2 * Real.pi * ρ) / c) n.natAbs) := by sorry
