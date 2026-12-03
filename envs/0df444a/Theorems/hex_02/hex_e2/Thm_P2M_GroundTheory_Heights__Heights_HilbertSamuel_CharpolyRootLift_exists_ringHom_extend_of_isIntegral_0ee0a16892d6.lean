-- Prove2me | Theorems.hex_02.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_exists_ringHom_extend_of_isIntegral_0ee0a16892d6
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_exists_ringHom_extend_of_isIntegral_0ee0a16892d6
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:46:21.12836+00:00
-- url     : https://prove2.me/theorems/02e2a140-bc8a-57c8-9795-948b1ac2bd96
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift exists ring Hom extend of is Integral 0ee0a16892d6: P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift exists r
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift exists ring Hom extend of is Integral 0ee0a16892d6 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift exists ring Hom extend of is Integral 0ee0a16892d6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PCharpolyRootLift.lean#L193-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PCharpolyRootLift.lean#L193-L196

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_exists_ringHom_extend_of_isIntegral_0ee0a16892d6 {R S K : Type*} [CommRing R] [CommRing S] [Field K] [IsAlgClosed K]
    [Algebra R S] [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S)) (f : R →+* K) :
    ∃ g : S →+* K, ∀ r, g (algebraMap R S r) = f r := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«CharpolyRootLift».«exists_ringHom_extend_of_isIntegral» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_exists_ringHom_extend_of_isIntegral_0ee0a16892d6
