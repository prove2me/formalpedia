-- Prove2me | Theorems.hex_29.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_exists_homogenization_153e89439d13
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_exists_homogenization_153e89439d13
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:46:21.128273+00:00
-- url     : https://prove2.me/theorems/29cf3b80-7021-5ce3-92aa-a75e3413416c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift exists homogenization 153e89439d13: P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift exists homogenization 15
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift exists homogenization 153e89439d13 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift exists homogenization 153e89439d13 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PCharpolyRootLift.lean#L79-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PCharpolyRootLift.lean#L79-L103

import Mathlib
import Definitions.hex_34.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsCharpolyRootLift
import Definitions.hex_77.hex_e2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsRingHomExtendOfIsIntegral
import Definitions.hex_2d.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PCharpolyRootLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.CharpolyRootLift

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_exists_homogenization_153e89439d13 {ι : Type*} (a : ι) (G : MvPolynomial ι ℚ) :
    ∃ (d : ℕ) (F : MvPolynomial ι ℚ), F.IsHomogeneous d ∧
      ∀ (K : Type) [Field K] [CharZero K] (y : ι → K), y a ≠ 0 →
        aeval y F = y a ^ d * aeval (fun k => y k / y a) G := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«CharpolyRootLift».«exists_homogenization» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_exists_homogenization_153e89439d13
