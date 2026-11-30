-- Prove2me | Theorems.hex_45.hex_04.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_kernelSum_neg_one_one_4642579579b2
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_kernelSum_neg_one_one_4642579579b2
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:42:53.353449+00:00
-- url     : https://prove2.me/theorems/4504569f-4357-501d-ba03-b8d457443467
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles kernel Sum neg one one 4642579579b2: P2 M Ground Theory Heights  Heights Flag Bundles kernel Sum neg one one 4642579579b2
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles kernel Sum neg one one 4642579579b2 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles kernel Sum neg one one 4642579579b2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PGKernelIdentity.lean#L66-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PGKernelIdentity.lean#L66-L72

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_cf.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PGKernelIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial Finset
variable {S : Type*} [CommRing S]

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_kernelSum_neg_one_one_4642579579b2 (k : ℕ) : kernelSum (-1 : S) 1 k = -(2 * k : S) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«kernelSum_neg_one_one» := P2M_GroundTheory_Heights__Heights_FlagBundles_kernelSum_neg_one_one_4642579579b2
