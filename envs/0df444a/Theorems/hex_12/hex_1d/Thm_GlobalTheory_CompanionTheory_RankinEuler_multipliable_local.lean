-- Prove2me | Theorems.hex_12.hex_1d.Thm_GlobalTheory_CompanionTheory_RankinEuler_multipliable_local
-- name    : GlobalTheory.CompanionTheory.RankinEuler.multipliable_local
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:15:47.254756+00:00
-- url     : https://prove2.me/theorems/121d9549-b320-52a0-80f3-05c821a7fb43
-- title:
--   Rankin Euler: multipliable local
-- statement:
--   The Rankin Euler construction uses the multipliable local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinBasicSecond.lean#L142-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinBasicSecond.lean#L142-L152

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_a0.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBasicSecond
import Theorems.hex_a5.hex_7c.Thm_GroundTheory_Automorphic_GodementSection_coe_localChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.GodementSection.coe_localChar


set_option autoImplicit false
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.LocalField Ad3
open GroundTheory.Automorphic.GodementSection (localChar coe_localChar partialLFunction)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinEuler

theorem GlobalTheory.CompanionTheory.RankinEuler.multipliable_local (S : Finset Pl) {s : ℂ} (hs : 1 < s.re) (ν : ∀ v : Pl, (Qv v)ˣ →* ℂˣ)
    (hν : ∀ v, IsUnit1 (ν v)) :
    Multipliable fun v : {v : Pl // v ∉ S} => localLFactor (ν v.1) s := by sorry
