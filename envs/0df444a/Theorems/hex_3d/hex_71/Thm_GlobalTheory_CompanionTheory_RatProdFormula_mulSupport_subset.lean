-- Prove2me | Theorems.hex_3d.hex_71.Thm_GlobalTheory_CompanionTheory_RatProdFormula_mulSupport_subset
-- name    : GlobalTheory.CompanionTheory.RatProdFormula.mulSupport_subset
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:05:17.051392+00:00
-- url     : https://prove2.me/theorems/3d71312c-d39b-5dc7-949f-bbdbfcbc88b4
-- title:
--   Rat Prod Formula: mul Support subset
-- statement:
--   The Rat Prod Formula construction uses the mul Support subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductFormulaModulusRational.lean#L44-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductFormulaModulusRational.lean#L44-L50

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_f2.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductFormulaModulusRational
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
open GlobalTheory.CompanionTheory.FexTheta
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RatProdFormula

theorem GlobalTheory.CompanionTheory.RatProdFormula.mulSupport_subset (α : ℚˣ) :
    (Function.mulSupport fun v : Pl => mp (Ad3.R.lc v (pri α)) (1 / 2)) ⊆
      Function.mulSupport (nf α) := by sorry
