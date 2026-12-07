-- Prove2me | Theorems.hex_45.hex_23.Thm_GlobalTheory_CompanionTheory_RS_exists_unit_one_add_generator
-- name    : GlobalTheory.CompanionTheory.RS.exists_unit_one_add_generator
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:12:33.78332+00:00
-- url     : https://prove2.me/theorems/45230bd6-5d32-51a8-8da1-b1fa62c96b70
-- title:
--   RS: exists unit one add generator
-- statement:
--   The RS construction uses the exists unit one add generator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FundamentalDomainIntegralCentralInvariance.lean#L190-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FundamentalDomainIntegralCentralInvariance.lean#L190-L248

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_a5.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainIntegralCentralInvariance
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
open GroundTheory.Global GroundTheory.Automorphic
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RS
open Ad3 Ad3.R

theorem GlobalTheory.CompanionTheory.RS.exists_unit_one_add_generator (r : ℝ) (hr : 0 < r) :
    ∃ z : Jd, md z ^ 2 = r ∧ ∀ c : HeckeCharacter ℚ, IsOfFinOrder c → c.toIdele z = 1 := by sorry
