-- Prove2me | Theorems.hex_18.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_charpoly_lmul_eq_minpoly_pow_f21ab24edec7
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_charpoly_lmul_eq_minpoly_pow_f21ab24edec7
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:46:22.372025+00:00
-- url     : https://prove2.me/theorems/18f8c312-ba85-5225-ab23-129a63e09853
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift charpoly lmul eq minpoly pow f21ab24edec7: P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift charpoly lmul eq
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift charpoly lmul eq minpoly pow f21ab24edec7 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift charpoly lmul eq minpoly pow f21ab24edec7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PCharpolyRootLift.lean#L28-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PCharpolyRootLift.lean#L28-L44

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_charpoly_lmul_eq_minpoly_pow_f21ab24edec7 {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (x : L) :
    LinearMap.charpoly (Algebra.lmul K L x) = minpoly K x ^ Module.finrank (IntermediateField.adjoin K {x}) L := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«CharpolyRootLift».«charpoly_lmul_eq_minpoly_pow» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_charpoly_lmul_eq_minpoly_pow_f21ab24edec7
