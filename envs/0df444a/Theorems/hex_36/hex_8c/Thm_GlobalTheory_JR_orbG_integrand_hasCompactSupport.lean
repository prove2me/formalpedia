-- Prove2me | Theorems.hex_36.hex_8c.Thm_GlobalTheory_JR_orbG_integrand_hasCompactSupport
-- name    : GlobalTheory.JR.orbG_integrand_hasCompactSupport
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T17:40:30.197404+00:00
-- url     : https://prove2.me/theorems/368cf75b-430a-403d-aabb-f0b0c26917d3
-- title:
--   JR: orb G integrand has Compact Support
-- statement:
--   The JR construction uses the orb G integrand has Compact Support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasCompactSupportJacquetRallisOrbitalIntegrand.lean#L57-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasCompactSupportJacquetRallisOrbitalIntegrand.lean#L57-L85

import Mathlib
import Definitions.hex_56.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormMulApplyLeOne
import Definitions.hex_d0.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisTransferFactorKrylovDet
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisBorderedMatrixNormalFormInvariantsStatement
import Definitions.hex_64.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasCompactSupportJacquetRallisOrbitalIntegrand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology

theorem GlobalTheory.JR.orbG_integrand_hasCompactSupport : ∀ (F : Type) [NontriviallyNormedField F] [LocallyCompactSpace F] (n : ℕ) (Y : Gl n F), Delta (inv Y) ≠ 0 → HasCompactSupport (fun g : GL (Fin n) F => unitG n F (act g Y) * omega (act g Y)) := by sorry
