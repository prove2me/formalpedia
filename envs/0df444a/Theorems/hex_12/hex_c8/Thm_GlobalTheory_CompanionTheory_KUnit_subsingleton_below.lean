-- Prove2me | Theorems.hex_12.hex_c8.Thm_GlobalTheory_CompanionTheory_KUnit_subsingleton_below
-- name    : GlobalTheory.CompanionTheory.KUnit.subsingleton_below
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:59:03.771372+00:00
-- url     : https://prove2.me/theorems/12c8ad9c-07dc-5e6f-93c8-cfca166290a6
-- title:
--   KUnit: subsingleton below
-- statement:
--   The KUnit construction uses the subsingleton below property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GlobalUnitIntegralAlmostEverywhere.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GlobalUnitIntegralAlmostEverywhere.lean#L23-L28

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_f1.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalUnitIntegralAlmostEverywhere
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KUnit

theorem GlobalTheory.CompanionTheory.KUnit.subsingleton_below (K : Type) [Field K] [NumberField K] (w : PlK K) :
    {v : Pl | w.asIdeal.LiesOver v.asIdeal}.Subsingleton := by sorry
