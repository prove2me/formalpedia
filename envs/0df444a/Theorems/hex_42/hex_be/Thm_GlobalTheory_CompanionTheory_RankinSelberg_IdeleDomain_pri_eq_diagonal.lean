-- Prove2me | Theorems.hex_42.hex_be.Thm_GlobalTheory_CompanionTheory_RankinSelberg_IdeleDomain_pri_eq_diagonal
-- name    : GlobalTheory.CompanionTheory.RankinSelberg.IdeleDomain.pri_eq_diagonal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:05.940019+00:00
-- url     : https://prove2.me/theorems/42beec35-d61b-5077-8d07-b9fb41a0aee9
-- title:
--   Idele Domain: pri eq diagonal
-- statement:
--   The Idele Domain construction uses the pri eq diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FundamentalDomainDescription.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FundamentalDomainDescription.lean#L14-L14

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_53.hex_76.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureQuotient
import Definitions.hex_fc.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainDescription
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelberg GlobalTheory.CompanionTheory.RankinSelberg.IdeleDomain
open Ad3.R

theorem GlobalTheory.CompanionTheory.RankinSelberg.IdeleDomain.pri_eq_diagonal (α : ℚˣ) : pri α = diagonal ℚ α := by sorry
