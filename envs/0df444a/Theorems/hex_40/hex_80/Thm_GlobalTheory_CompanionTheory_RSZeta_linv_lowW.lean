-- Prove2me | Theorems.hex_40.hex_80.Thm_GlobalTheory_CompanionTheory_RSZeta_linv_lowW
-- name    : GlobalTheory.CompanionTheory.RSZeta.linv_lowW
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:14:47.057391+00:00
-- url     : https://prove2.me/theorems/40806f3f-d7b7-588a-b870-0fdbf99a427d
-- title:
--   RSZeta: linv low W
-- statement:
--   The RSZeta construction uses the linv low W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableOnLowerZetaIntegrand.lean#L45-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableOnLowerZetaIntegrand.lean#L45-L46

import Mathlib
import Definitions.hex_83.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModuleCpowDetInverseTwist
import Definitions.hex_9d.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOnLowerZetaIntegrand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSZeta

theorem GlobalTheory.CompanionTheory.RSZeta.linv_lowW {H : G2 → ℂ} (hH : Aut H) (σ : ℝ) : LInv (lowW H σ) := by sorry
